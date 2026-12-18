// BLACK DOT production board: Buzz plugin, API v1, plain JS, no build step.
// Three parts: the shared live data (createStore), the board's rules (createCore), the page (mountBoard).
//
// DATA: every document of the original board is one Buzz artifact (kind 45010) in the
// Post Production channel. Artifact type = "blackdot.<collection>"; content =
// {"v":1,"id":"<doc id>","data":{...original fields...}}. Who can see or edit the board
// is decided by that channel: readers of the channel see it, people who can post can edit.

export const inject = ["react", "pages", "relay"];
// Also exported so another program (tests, a command for an agent) runs this same data code.
export { createStore, createCore, artifactId, sha256, isDay, BoardError, COLLECTIONS, CHANNEL_ID, KIND, TYPE_PREFIX };

// The channel that holds the board. Pinned by id: renaming it, or making another channel with
// the same name, can never move the board or split its data.
const CHANNEL_ID = "89ae948b-3316-48ae-94c8-72499c9ee0bd";
const CHANNEL_NAME = "Post Production"; // only shown until the real name has loaded
const COLLECTIONS = ["tasks", "projects", "members", "episodes", "queues", "orders", "settings", "edjobs"];
const KIND = 45010;
const TYPE_PREFIX = "blackdot.";
const TYPES = COLLECTIONS.map(c => TYPE_PREFIX + c);
const MAX_CONTENT_BYTES = 256 * 1024; // relay limit for one artifact
const PAGE_SIZE = 100;
const WRITE_TIMEOUT_MS = 30000;
const MAX_WRITE_TRIES = 5;

/* ---------- small helpers ---------- */
const utf8 = new TextEncoder();
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const clone = v => (v === undefined ? undefined : JSON.parse(JSON.stringify(v)));
const isObj = v => !!v && typeof v === "object" && !Array.isArray(v);
const tagOf = (event, name) => (event.tags.find(t => t[0] === name) || [])[1];
/** A real calendar day as YYYY-MM-DD. */
const isDay = v => /^\d{4}-\d\d-\d\d$/.test(v) && !isNaN(Date.parse(v)) && new Date(v).toISOString().slice(0, 10) === v;

function sha256(text) {
  const K = sha256.K || (sha256.K = (() => {
    const out = []; let n = 2;
    while (out.length < 64) { let p = true; for (let i = 2; i * i <= n; i++) if (n % i === 0) { p = false; break; } if (p) out.push((Math.cbrt(n) % 1) * 4294967296 | 0); n++; }
    return out;
  })());
  const H = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
  const msg = utf8.encode(text), len = msg.length;
  const buf = new Uint8Array(((len + 8 >> 6) + 1) * 64); buf.set(msg); buf[len] = 0x80;
  const view = new DataView(buf.buffer); view.setUint32(buf.length - 4, len * 8);
  const w = new Int32Array(64), r = (x, n) => x >>> n | x << 32 - n;
  for (let o = 0; o < buf.length; o += 64) {
    for (let i = 0; i < 16; i++) w[i] = view.getInt32(o + i * 4);
    for (let i = 16; i < 64; i++) { const a = w[i - 15], b = w[i - 2]; w[i] = w[i - 16] + (r(a, 7) ^ r(a, 18) ^ a >>> 3) + w[i - 7] + (r(b, 17) ^ r(b, 19) ^ b >>> 10) | 0; }
    let [a, b, c, d, e, f, g, h] = H;
    for (let i = 0; i < 64; i++) {
      const t1 = h + (r(e, 6) ^ r(e, 11) ^ r(e, 25)) + (e & f ^ ~e & g) + K[i] + w[i] | 0;
      const t2 = (r(a, 2) ^ r(a, 13) ^ r(a, 22)) + (a & b ^ a & c ^ b & c) | 0;
      h = g; g = f; f = e; e = d + t1 | 0; d = c; c = b; b = a; a = t1 + t2 | 0;
    }
    [a, b, c, d, e, f, g, h].forEach((v, i) => { H[i] = H[i] + v | 0; });
  }
  const out = new Uint8Array(32), dv = new DataView(out.buffer); H.forEach((v, i) => dv.setInt32(i * 4, v)); return out;
}

/** NIP-AR standard derivation: the same channel + type + doc id always names the same
 * artifact, so two people creating e.g. settings/holidays at once can't make two copies. */
function artifactId(channelId, type, docId) {
  const b = sha256("nip-ar-artifact\0" + channelId + "\0" + type + "\0" + docId).slice(0, 16);
  b[6] = b[6] & 0x0f | 0x80; b[8] = b[8] & 0x3f | 0x80;
  const h = Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
  return h.slice(0, 8) + "-" + h.slice(8, 12) + "-" + h.slice(12, 16) + "-" + h.slice(16, 20) + "-" + h.slice(20);
}

function cutBytes(text, max) {
  let out = String(text);
  while (utf8.encode(out).length > max) out = Array.from(out).slice(0, -1).join("");
  return out;
}

class BoardError extends Error { constructor(code, message, extra) { super(message); this.code = code; Object.assign(this, extra); } }

/* ---------- shared live data ---------- */
/** Follows the Post Production channel and keeps every board document
 * current. `listener` runs after any change; read `state` and `docs(col)`. */
function createStore(relay, listener) {
  const life = new AbortController();
  const state = { phase: "connecting", channel: null, canWrite: false, loaded: false, mode: "", error: "" };
  let session = null, scope = null, bound = null; // bound = live subscription for one session + channel
  let heads = new Map();      // artifact id -> parsed head, as the relay last reported
  const mine = new Map();     // artifact id -> { head, before }: accepted here, not yet reported back
  const parsed = new WeakMap();
  let looking = false, looked = false, disposed = false, retry = 0;

  const emit = () => { if (!disposed) listener(); };
  const set = patch => { Object.assign(state, patch); emit(); };

  function parse(event) {
    if (parsed.has(event)) return parsed.get(event);
    let head = null;
    const type = tagOf(event, "type"), d = tagOf(event, "d"), h = tagOf(event, "h");
    if (event.kind === KIND && d && h && TYPES.includes(type)) {
      const col = type.slice(TYPE_PREFIX.length);
      if (tagOf(event, "op") === "delete") head = { d, h, col, rev: event.id, deleted: true };
      else try {
        const c = JSON.parse(event.content);
        // Ignore anything that isn't a board record, or that claims another record's id.
        if (c && c.v === 1 && typeof c.id === "string" && isObj(c.data) && artifactId(h, type, c.id) === d)
          head = { d, h, col, id: c.id, data: c.data, rev: event.id, deleted: false };
      } catch (e) { /* not ours */ }
    }
    parsed.set(event, head); return head;
  }

  function accept(events) {
    const next = new Map();
    for (const event of events) { const x = parse(event); if (x && !x.deleted && x.h === state.channel.id) next.set(x.d, x); }
    heads = next;
    // Drop a local save once the relay reports anything other than what came before it.
    for (const [d, own] of mine) { const now = next.get(d); if ((now ? now.rev : null) !== own.before) mine.delete(d); }
    set({ loaded: true, phase: "live", error: "" });
  }
  const headOf = d => { const own = mine.get(d); if (own) return own.head; return heads.get(d) || null; };

  function unbind() { if (bound) { const b = bound; bound = null; b.stop(); } }

  const guard = signal => AbortSignal.any([life.signal, signal || AbortSignal.timeout(WRITE_TIMEOUT_MS)]);

  /** Live set from the relay; falls back to reads + follow where the relay has no sync. */
  function bind() {
    unbind();
    const s = session, channelId = state.channel.id, stops = [];
    let on = true, reads = false;
    bound = { session: s, channelId, stop() { on = false; stops.splice(0).forEach(f => { try { f(); } catch (e) { console.error(e); } }); } };
    const filter = { artifact: "current", kinds: [KIND], "#h": [channelId], "#type": TYPES };

    const viaReads = () => {
      if (!on || reads) return; reads = true; state.mode = "reads";
      let running = false, again = false, timer = 0, delay = 2000;
      const load = async () => {
        if (!on) return;
        if (running) { again = true; return; }
        running = true; again = false;
        try {
          const all = new Map();
          for (let offset = 0; ; offset += PAGE_SIZE) {
            const page = await s.snapshotRead([{ ...filter, limit: PAGE_SIZE, offset }], { signal: guard() });
            page.forEach(e => all.set(tagOf(e, "d"), e));
            if (page.length < PAGE_SIZE) break;
          }
          if (on && !again) { delay = 2000; accept([...all.values()]); }
        } catch (e) {
          if (on) { console.error("BLACK DOT read failed", e); set({ phase: state.loaded ? "stale" : "error", error: String(e && e.message || e) }); timer = setTimeout(load, delay); delay = Math.min(delay * 2, 60000); }
        } finally { running = false; if (on && again) soon(); }
      };
      const soon = () => { clearTimeout(timer); timer = setTimeout(load, 250); };
      if (s.artifacts && s.artifacts.follow) stops.push(s.artifacts.follow([channelId], events => { if (events.some(e => e.kind === KIND && TYPES.includes(tagOf(e, "type")))) soon(); }));
      const poll = setInterval(load, 60000); // covers changes missed while disconnected
      stops.push(() => { clearTimeout(timer); clearInterval(poll); });
      load();
    };

    if (!s.artifactSync || !s.artifacts || !s.artifacts.sync) return viaReads();
    let view;
    try { view = s.artifacts.sync(filter); } catch (e) { console.error("BLACK DOT sync unavailable", e); return viaReads(); }
    state.mode = "sync";
    const take = () => {
      if (!on || reads) return;
      const snap = view.snapshot();
      if (snap.status === "live") accept(snap.events);
      else if (snap.status === "unsupported" || snap.status === "error") { view.dispose(); viaReads(); }
      else if (snap.status === "restricted") { heads = new Map(); mine.clear(); set({ phase: "restricted", loaded: false, error: snap.error || "" }); }
      else set({ phase: state.loaded ? "stale" : "connecting" }); // keep showing the last full set
    };
    stops.push(view.subscribe(take), () => view.dispose());
    take();
  }

  function pickChannel() {
    if (!session || disposed) return;
    const q = session.channels;
    const usable = c => c && !c.archived && !c.cached && !c.metadataPending;
    const c = [q.list().channels.find(x => x.id === CHANNEL_ID), q.get && q.get(CHANNEL_ID)].find(usable);
    if (c) {
      state.channel = c;
      state.canWrite = !!session.configArtifactWriter && !c.readOnly && !!(c.viewerMembership && c.viewerMembership.joined);
      if (!bound || bound.session !== session || bound.channelId !== c.id) bind(); else emit();
      return;
    }
    if (q.list().status !== "ready") return set({ phase: state.loaded ? "stale" : "connecting" });
    if (!looked && q.resolve) { // an open channel this person hasn't joined: view only
      if (looking) return;
      looking = true; const s = session;
      q.resolve([CHANNEL_ID], { signal: life.signal })
        .then(() => { if (session === s) looked = true; }, e => {
          console.error("BLACK DOT channel lookup failed", e);
          if (!disposed && session === s) { set({ phase: state.loaded ? "stale" : "error", error: String(e && e.message || e) }); retry = setTimeout(pickChannel, 5000); }
          return "failed";
        })
        .then(r => { looking = false; if (r !== "failed" || session !== s) pickChannel(); });
      return;
    }
    unbind(); heads = new Map(); mine.clear();
    set({ phase: "nochannel", channel: null, canWrite: false, loaded: false });
  }

  let offList = null;
  function onRelay() {
    const snap = relay.snapshot();
    if (snap.origin && scope && snap.origin !== scope) { // another community: never mix data
      unbind(); heads = new Map(); mine.clear(); session = null; state.channel = null; state.loaded = false; state.canWrite = false;
    }
    if (snap.status !== "ready" || snap.cached) {
      session = null; state.canWrite = false; unbind(); if (offList) { offList(); offList = null; }
      return set({ phase: snap.status === "disconnected" && !state.loaded ? "offline" : state.loaded ? "stale" : "connecting", error: snap.error || "" });
    }
    if (snap.session === session) return;
    unbind(); if (offList) offList();
    session = snap.session; scope = snap.origin || scope; looked = false; clearTimeout(retry);
    offList = session.channels.subscribeList(pickChannel, { traffic: false });
    session.channels.ensureList();
    pickChannel();
  }

  async function readHead(d, type) {
    // A lookup that names `d` also returns a deletion, which "current" lists leave out.
    const [event] = await session.snapshotRead([{ kinds: [KIND], "#h": [state.channel.id], "#d": [d], limit: 1, consistency: "strong" }], { signal: guard() });
    if (!event) return null;
    const x = parse(event);
    if (!x) throw new BoardError("unsupported", "record format not supported: " + type);
    return x;
  }

  /** One safe write. `change(head)` returns the new data, `undefined` to delete, or the same
   * object for "nothing to do". The relay refuses a save made from an old version, so on a
   * conflict this reloads the newest version and applies the same change to that. */
  async function write(col, id, change) {
    if (!COLLECTIONS.includes(col)) throw new Error("Unknown collection " + col);
    if (!session || !state.channel || !session.configArtifactWriter) throw new BoardError("offline", "not connected");
    if (!state.canWrite) throw new BoardError("denied", "read only");
    const s = session, channelId = state.channel.id, type = TYPE_PREFIX + col, d = artifactId(channelId, type, id);
    const still = () => { if (disposed || session !== s || !state.channel || state.channel.id !== channelId) throw new BoardError("offline", "connection changed"); };
    let head = headOf(d);
    for (let attempt = 1; ; attempt++) {
      const live = head && !head.deleted ? head : null;
      const data = change(live ? live.data : null, !!(head && head.deleted));
      if (live && data === live.data) return live;
      if (data === undefined && !live) return null;
      const op = data === undefined ? "delete" : live ? "update" : head ? "restore" : "create";
      const content = op === "delete" ? "" : JSON.stringify({ v: 1, id, data });
      if (utf8.encode(content).length > MAX_CONTENT_BYTES) throw new BoardError("too_large", "record is over 256 KB");
      const tags = [["ar", "1"], ["d", d], ["h", channelId], ["type", type], ["op", op]];
      if (head) tags.push(["prev", head.rev]);
      if (op !== "delete") tags.push(["title", cutBytes(String(data.name || data.title || "").trim() || col + " " + id, 512)]);
      const signal = guard();
      const event = await s.configArtifactWriter.sign({ kind: KIND, content, tags, created_at: Math.floor(Date.now() / 1000) }, signal);
      still();
      const before = (heads.get(d) || {}).rev || null;
      const done = op === "delete" ? { d, h: channelId, col, rev: event.id, deleted: true } : { d, h: channelId, col, id, data: clone(data), rev: event.id, deleted: false };
      try { await s.configArtifactWriter.publish(event, signal); }
      catch (error) {
        still();
        // The save may have landed even though the answer was lost: ask before deciding.
        let now; try { now = await readHead(d, type); } catch (e) { throw error; }
        still();
        if (!now || now.rev !== event.id) {
          if ((now ? now.rev : null) === (head ? head.rev : null) || attempt >= MAX_WRITE_TRIES) throw error;
          head = now; continue;
        }
      }
      still();
      // The live feed can report this save, or a newer one, before publish() returns.
      if (((heads.get(d) || {}).rev || null) === before) mine.set(d, { head: done, before });
      emit();
      return done;
    }
  }

  const off = relay.subscribe(onRelay);
  return {
    state, start: onRelay,
    docs(col) {
      const out = [];
      for (const [d, x] of heads) if (x.col === col && !mine.has(d)) out.push(x);
      for (const own of mine.values()) if (own.head.col === col && !own.head.deleted) out.push(own.head);
      return out.map(x => ({ ...clone(x.data), id: x.id }));
    },
    /** Save a form without undoing other people's work. `base` = the record the person started
     * from (null = new), `initial` = what the untouched form would save. A field someone else
     * changed meanwhile stays theirs unless this person changed it too; then: BoardError
     * "conflict" with `fields`, or ours with `force`. Objects merge field by field. */
    save(col, id, body, { base = null, initial, force } = {}) {
      const clean = o => { const r = clone(o) || {}; delete r.id; delete r.updatedAt; return r; };
      const next = clean(body), old = base ? clean(base) : null, start = initial ? clean(initial) : null, stamp = new Date().toISOString();
      return write(col, id, head => {
        if (old && !head) throw new BoardError("gone", "deleted by someone else");
        if (!head) return { ...next, updatedAt: stamp };
        const clash = [], blank = x => x === "" || x === undefined || x === null; let touched = false;
        const merge = (h, b, i, n, path) => {
          const out = { ...h };
          for (const k in n) {
            const at = path ? path + "." + k : k, was = b ? b[k] : undefined, first = i && k in i ? i[k] : was;
            if (same(h[k], n[k])) continue;
            if (isObj(n[k]) && (isObj(h[k]) || h[k] === undefined)) { out[k] = merge(h[k] || {}, isObj(was) ? was : null, isObj(first) ? first : null, n[k], at); continue; }
            if (!same(h[k], was) && !(blank(h[k]) && blank(was))) { if (same(n[k], first)) continue; clash.push(at); }
            out[k] = n[k]; touched = true;
          }
          return out;
        };
        const out = merge(head, old, start, next, "");
        if (clash.length && !force) throw new BoardError("conflict", "changed by someone else: " + clash.join(", "), { fields: clash });
        return touched ? { ...out, updatedAt: stamp } : head;
      });
    },
    /** Merge a partial change (nested objects merge too), like the original db's update(). */
    update(col, id, patch) {
      const merge = (a, b) => { const o = { ...a }; for (const k in b) { if (b[k] === undefined) continue; o[k] = isObj(b[k]) && isObj(o[k]) ? merge(o[k], b[k]) : clone(b[k]); } return o; };
      return write(col, id, head => { if (!head) throw new BoardError("gone", "not found"); return merge(head, patch); });
    },
    /** `fn(newest data or null)` returns the new data, or the same object for "no change". */
    change: (col, id, fn) => write(col, id, fn),
    remove: (col, id) => write(col, id, () => undefined),
    async upload(file) {
      if (!session || !state.canWrite || !session.attachments) throw new BoardError("denied", "uploads are not available");
      const r = await session.attachments.upload(file, state.channel.id, guard(AbortSignal.timeout(120000)));
      if (!r || typeof r.url !== "string") throw new Error("upload gave no address"); return r.url;
    },
    media: url => (session && session.media ? session.media(url) : undefined),
    dispose() { disposed = true; clearTimeout(retry); off(); if (offList) offList(); unbind(); life.abort(); },
  };
}

/* ---------- the board's rules, shared by the page and by commands ---------- */
/** Everything the board knows and can do, without a page: working days and holidays, planning back
 * from the air date, the editor queue, crew <-> ใบงาน sync, and every save. `store` needs docs(),
 * save(), update(), change() and remove(); `say` gets short Thai notices; `clock` gives "now".
 * The rule functions are the original board's own. */
function createCore(store, say, clock) {
  const S = {}; COLLECTIONS.forEach(c => { S[c] = []; });
  const DATES = new Set(["date", "start", "due", "end", "startDate", "deadline", "shootDate", "airDate", "tapeDate", "spotDate", "dueDate", "perDate"]);
  // A malformed date from anywhere is treated as "no date", so it can't break a view or a plan.
  const tidy = v => { if (Array.isArray(v)) v.forEach(tidy); else if (isObj(v)) for (const k in v) { if (DATES.has(k)) { if (typeof v[k] !== "string" || !isDay(v[k])) v[k] = ""; } else tidy(v[k]); } return v; };
  const refresh = () => { COLLECTIONS.forEach(c => { S[c] = store.docs(c).map(tidy).sort((a, b) => (a.id < b.id ? -1 : 1)); }); };
  const todayISO = () => isoOf(clock ? clock() : new Date());
const TEAMS=[
  {key:"Producer",label:"Producer",c:"var(--t-producer)",types:["Budget / Quotation","Timeline / Schedule","Client Meeting","ขออนุมัติงาน (Approval)","Vendor / Supplier","Report / สรุปงาน"]},
  {key:"Creative",label:"Creative",c:"var(--t-creative)",types:["Concept / Idea","Script","Storyboard","Pitch Deck","Research","Mood & Tone"]},
  {key:"Content Creator",label:"Content Creator",c:"var(--t-content)",types:["Content Plan","ถ่ายทำ (Shoot)","Caption / Copy","Live","Short-form","Community"]},
  {key:"Graphic",label:"Graphic",c:"var(--t-graphic)",types:["Key Visual","Artwork Social","Thumbnail","Motion Graphic","Banner / Ads","Presentation"]},
  {key:"Editor",label:"Editor",c:"var(--t-editor)",types:["Rough Cut","Final Cut","Color Grading","Sound Mix","Subtitle","Export / Resize"]},
  {key:"Production Support & Co-ordinator",label:"Production Support & Co-ordinator",c:"var(--t-coord)",types:["Location / Permit","Booking อุปกรณ์ / สตูดิโอ","Casting / Talent","Call Sheet","Logistics / เดินทาง","เอกสาร / Release Form","Catering / สวัสดิการกองถ่าย"]}
];
const STATUSES=[
  {k:"todo",l:"ยังไม่เริ่ม",c:"#98A2B3"},
  {k:"doing",l:"กำลังทำ",c:"#2E90FA"},
  {k:"review",l:"รอตรวจ",c:"#F2A60C"},
  {k:"revision",l:"แก้ไข",c:"#F04438"},
  {k:"client",l:"รอลูกค้าอนุมัติ",c:"#7A5AF8"},
  {k:"done",l:"เสร็จแล้ว",c:"#12B76A"},
  {k:"hold",l:"พักไว้",c:"#C0C5CF"}
];
const STEP_GROUPS=[
  {team:"Producer",steps:[["p_backup","Backup Footage","Backup Footage"],["p_script","ตรวจสคริปต์ และข้อมูลของแต่ละเทป","ตรวจสคริปต์"],["p_brief","ทำบรีฟสำหรับบรีฟ Graphic","บรีฟ Graphic"],["p_sub","ใส่ซับรายการ","ใส่ซับ"],["p_draft","ตรวจดราฟเทป","ตรวจดราฟ"],["p_final_tv","Final เทปสำหรับส่งช่อง","Final ส่งช่อง"],["p_final_yt","Final VDO สำหรับลง YouTube","Final YouTube"]]},
  {team:"Creative",steps:[["c_research","รีเสิร์ช หาข้อมูลแขก","รีเสิร์ชแขก"],["c_script","ทำสคริปต์ และข้อมูลแขก","สคริปต์ + ข้อมูลแขก"],["c_brief","ทำบรีฟสำหรับบรีฟ Graphic","บรีฟ Graphic"],["c_draft","ตรวจดราฟเทป","ตรวจดราฟ"],["c_final_tv","Final เทปสำหรับส่งช่อง","Final ส่งช่อง"],["c_final_yt","Final VDO สำหรับลง YouTube","Final YouTube"]]},
  {team:"Content Creator",steps:[["cc_sub","ใส่ซับรายการ","ใส่ซับ"],["cc_short","ทำสคริปต์สำหรับถ่ายคลิปสั้น","สคริปต์คลิปสั้น"],["cc_promo","ทำภาพโปรโมท และแคปชัน","ภาพโปรโมท + แคปชัน"]]},
  {team:"Graphic",steps:[["g_promo","ทำภาพโปรโมท","ภาพโปรโมท"],["g_activity","ทำกราฟิกกิจกรรมท้ายรายการ","กราฟิกกิจกรรม"]]},
  {team:"Editor",steps:[["e_full","ตัดเทป Full EP.","ตัด Full EP."],["e_fix_cp","ส่งตรวจ C&P","ส่งตรวจ C&P"],["e_fix_per","ส่งตรวจพี่เปอร์","ส่งตรวจพี่เปอร์"],["e_sub","ใส่ซับรายการ","ใส่ซับ"],["e_spot","ตัด SPOT ความยาว 30 วินาที","SPOT 30s"],["e_teaser","ตัด Teaser ความยาว 1 นาที","Teaser 1 นาที"],["e_yt","ทำรายการ Version YouTube","Version YouTube"]]}
];
const ALL_STEPS=STEP_GROUPS.flatMap(g=>g.steps.map(x=>({key:x[0],full:x[1],short:x[2],team:g.team})));
const STEP_ST=[{k:"todo",l:"ยังไม่เริ่ม",i:""},{k:"doing",l:"กำลังทำ",i:""},{k:"done",l:"เสร็จแล้ว",i:"✓"},{k:"na",l:"ไม่ต้องทำ",i:"–"}];
const TAPE=[{k:"normal",l:"เทปธรรมดา"},{k:"client",l:"เทปลูกค้า"}];
const PRIOS=[{k:1,l:"ด่วนมาก"},{k:2,l:"สูง"},{k:3,l:"กลาง"},{k:4,l:"ต่ำ"}];
const PSTAT=["Pitching","Pre-production","Production","Post-production","ส่งงานแล้ว","พักไว้"];
const TH_M=["ม.ค.","ก.พ.","มี.ค.","เม.ย.","พ.ค.","มิ.ย.","ก.ค.","ส.ค.","ก.ย.","ต.ค.","พ.ย.","ธ.ค."];
const TH_MF=["มกราคม","กุมภาพันธ์","มีนาคม","เมษายน","พฤษภาคม","มิถุนายน","กรกฎาคม","สิงหาคม","กันยายน","ตุลาคม","พฤศจิกายน","ธันวาคม"];
const TH_WD=["อา.","จ.","อ.","พ.","พฤ.","ศ.","ส."];
const EVK={shoot:"ถ่ายทำ",air:"ออกอากาศ",reserve:"Reserve",spotd:"ส่ง SPOT",tape:"ส่งเทป",research:"Research",meeting:"Meeting",shootx:"ถ่ายทำเพิ่มเติม",yindee:"YINDEE",other:"คิวทั่วไป",due:"ส่งตรวจ C&P",per:"ส่งตรวจพี่เปอร์"};
const ST3=[{k:"todo",l:"ยังไม่ได้ทำ"},{k:"doing",l:"กำลังดำเนินการ"},{k:"done",l:"ทำแล้ว"}];
const STNA={k:"na",l:"ไม่มี"};
const ORDER=[
  {sec:"producer",team:"Producer",items:[
    {k:"backup",l:"Backup Footage",st:true},
    {k:"script",l:"ตรวจสคริปต์ และข้อมูลของแต่ละเทป",st:true},
    {k:"brief",l:"ทำบรีฟสำหรับบรีฟ Graphic",st:true,na:true},
    {k:"sub",l:"ใส่ซับรายการ",st:true,sublink:true},
    {k:"draft",l:"ตรวจดราฟเทป",st:true,rev:"internal"},
    {k:"finalTv",l:"Final เทปสำหรับส่งช่อง",st:true},
    {k:"finalYt",l:"Final VDO สำหรับลง YouTube",st:true},
    {k:"backupExport",l:"Backup Export",st:true}]},
  {sec:"creative",team:"Creative",items:[
    {k:"script",l:"Script & Information Guest",st:true,link:"Link Script"},
    {k:"activity",l:"กิจกรรมท้ายรายการ",activity:true},
    {k:"chkFull",l:"ตรวจเทป Full VDO",st:true,rev:"internal"},
    {k:"chkYT",l:"ตรวจเทป YouTube",st:true},
    {k:"chkSpot",l:"ตรวจ SPOT",st:true},
    {k:"chkTeaser",l:"ตรวจ TEASER",st:true}]},
  {sec:"editor",team:"Editor",items:[
    {k:"full",l:"ตัด Full VDO",st:true,dates:true,dueL:"วัน Onair"},
    {k:"spot",l:"ชิ้นงาน SPOT",st:true,dates:true},
    {k:"teaser",l:"ชิ้นงาน Teaser",st:true,dates:true},
    {k:"cmCP",l:"ส่งตรวจ C&P",st:true,one:"วันส่งตรวจ C&P"},
    {k:"cmPer",l:"ส่งตรวจพี่เปอร์",st:true,one:"วันส่งตรวจพี่เปอร์"},
    {k:"cmClient",l:"แก้ Comment ลูกค้า",st:true,dates:true,clientOnly:true},
    {k:"subtitle",l:"ใส่ Subtitle",st:true,dates:true,who:true},
    {k:"online",l:"ชิ้นงาน Online",text:"จำนวนชิ้น",ph:"เช่น 5 ชิ้น",st:true,dates:true,who:true}]},
  {sec:"content",team:"Content Creator",brief:true,items:[
    {k:"clips",l:"คลิปสั้น",text:"จำนวนคลิป / รายละเอียด",ph:"เช่น 3 คลิป",link:"Link Script",st:true,dates:true},
    {k:"thSpot",l:"ชิ้นงาน Thumbnail SPOT & Caption",st:true,dates:true},
    {k:"thTeaser",l:"ชิ้นงาน Thumbnail TEASER & Caption",st:true,dates:true},
    {k:"thFull",l:"ชิ้นงาน Thumbnail Full VDO & Caption",st:true,dates:true}]},
  {sec:"graphic",team:"Graphic",brief:true,items:[
    {k:"thSpot",l:"ชิ้นงาน Thumbnail SPOT",st:true,dates:true},
    {k:"thTeaser",l:"ชิ้นงาน Thumbnail TEASER",st:true,dates:true},
    {k:"thFull",l:"ชิ้นงาน Thumbnail Full VDO",st:true,dates:true},
    {k:"activity",l:"ชิ้นงาน กิจกรรมท้ายรายการ",st:true,na:true,dates:true}]}
];
const ED_KEYS=["full","spot","teaser","cmCP","cmPer","cmClient","subtitle","online"];
const SPLIT={subtitle:{l:"ใส่ Subtitle",sh:"Sub",ph:"ph-sub",after:"หลังส่งตรวจเสร็จ"},online:{l:"ชิ้นงาน Online",sh:"Online",ph:"ph-onl",after:"หลัง Subtitle เสร็จ"}};
const DEF_TPL={cut:9,spot:1,cp:1,per:1,client:2,sub:2,teaser:1,online:2,spotLead:7,teaserLead:6,afterShoot:1};
const TPL_LABEL={cut:"ตัด Full VDO (ให้เสร็จวันส่งตรวจ C&P · ถ้าไม่ได้ใส่วันส่งตรวจ ใช้จำนวนวันนี้)",spot:"ตัด SPOT (Fix ให้เสร็จวันส่ง SPOT)",spotLead:"ส่ง SPOT ก่อนวันพุธส่งเทป (วันปฏิทิน · 7 = พุธของสัปดาห์ก่อนหน้า)",teaserLead:"ส่ง Teaser ก่อนวันออกอากาศอย่างน้อย (วันปฏิทิน)",afterShoot:"เริ่มตัดได้หลังวันถ่ายทำ (วันทำงาน)",cp:"ส่งตรวจ C&P",per:"ส่งตรวจพี่เปอร์",client:"แก้ Comment ลูกค้า (เฉพาะเทปลูกค้า)",sub:"ใส่ Subtitle",teaser:"Teaser (เสร็จก่อนออกอากาศ 5–7 วัน)",online:"ชิ้นงาน Online"};
const FIT_LABEL={cut:"ตัด Full VDO",spot:"SPOT",teaser:"Teaser",cp:"ส่งตรวจ C&P",per:"ส่งตรวจพี่เปอร์",client:"แก้ Comment ลูกค้า",sub:"ใส่ Subtitle",online:"ชิ้นงาน Online"};
const TEASER_LATE=5,TEASER_EARLY=7;
const ANCH=[["full","dueDate"],["cmCP","perDate"],["spot","spotDate"]];
const team=k=>TEAMS.find(t=>t.key===k)||{key:k,label:k||"—",c:"var(--muted)",types:[]};
const status=k=>STATUSES.find(s=>s.k===k)||STATUSES[0];
const member=id=>S.members.find(m=>m.id===id);
const project=id=>S.projects.find(p=>p.id===id);
function daysBetween(a,b){const pa=a.split("-").map(Number),pb=b.split("-").map(Number);return Math.round((Date.UTC(pb[0],pb[1]-1,pb[2])-Date.UTC(pa[0],pa[1]-1,pa[2]))/864e5);}
function daysLeft(d){return d?daysBetween(todayISO(),d):null;}
function fmtD(d){if(!d)return"—";const p=d.split("-").map(Number);return p[2]+" "+TH_M[p[1]-1];}
function isOpen(t){return t.status!=="done"&&t.status!=="hold";}
function alertOf(t){if(!isOpen(t)||!t.deadline)return null;const d=daysLeft(t.deadline);return d<0?"overdue":d<=2?"soon":"ok";}
function uid(){return Date.now().toString(36)+Math.random().toString(36).slice(2,7);}
function isoOf(d){return d.getFullYear()+"-"+String(d.getMonth()+1).padStart(2,"0")+"-"+String(d.getDate()).padStart(2,"0");}
function sortProjects(list){
  return [...list].sort((a,b)=>(a.airDate||"9999").localeCompare(b.airDate||"9999")||(a.shootDate||"9999").localeCompare(b.shootDate||"9999")||String(a.name).localeCompare(String(b.name),"th"));
}
function projDone(p){return p.status==="ส่งงานแล้ว"||(p.airDate&&p.airDate<todayISO());}
function crewOf(p,tk){
  const set=[];const cr=(p.crew&&Array.isArray(p.crew[tk]))?p.crew[tk]:[];
  cr.forEach(id=>{if(member(id)&&!set.some(x=>x.id===id))set.push({id,assigned:true,n:0});});
  ALLT().forEach(t=>{if(t.projectId===p.id&&t.team===tk&&t.assigneeId&&member(t.assigneeId)){let x=set.find(y=>y.id===t.assigneeId);if(!x){x={id:t.assigneeId,assigned:false,n:0};set.push(x);}if(isOpen(t))x.n++;}});
  return set;
}
function stOf(ep,key){const v=ep.steps&&ep.steps[key];return (v&&v.s)||"todo";}
function epStats(ep,keys){keys=keys||ALL_STEPS.map(x=>x.key);let d=0,t=0,g=0;keys.forEach(k=>{const v=stOf(ep,k);if(v==="na")return;t++;if(v==="done")d++;else if(v==="doing")g++;});return {d,t,g,pct:t?Math.round(d/t*100):100};}
function epName(ep){return "EP."+(ep.no!==undefined&&ep.no!==""?ep.no:"?")+(ep.title?" "+ep.title:"");}
function epTape(e){return e.tapeType||((project(e.projectId)||{}).tapeType)||"";}
function tieList(p){return Array.isArray(p&&p.tieIns)?p.tieIns.filter(Boolean):[];}
function workload(n){return n>=6?["heavy","หนัก"]:n>=3?["norm","ปกติ"]:["free","ว่าง"];}
function st3Label(k){return (ST3.concat([STNA]).find(x=>x.k===k)||ST3[0]).l;}
function orderOf(pid){return S.orders.find(o=>o.id===pid);}
function oget(o,sec,k){return (o&&o[sec]&&o[sec][k])||{};}
function virtualTasks(){
  const out=[];
  S.orders.forEach(o=>{const p=project(o.id);if(!p)return;
    ORDER.forEach(g=>{const as=(o[g.sec]&&o[g.sec].assignee)||"";
      g.items.forEach(it=>{if(!it.st)return;const v=oget(o,g.sec,it.k);if(v.s==="na")return;
        out.push({id:"o~"+o.id+"~"+g.sec+"~"+it.k,virtual:true,projectId:o.id,sec:g.sec,key:it.k,team:g.team,title:it.l+(it.text&&v.text?" ("+v.text+")":""),assigneeId:(it.who&&v.as)||as,startDate:v.start||"",deadline:(g.sec==="editor"&&it.k==="full"?fullEnd(o.editor,p):v.due)||v.date||"",status:v.s||"todo",priority:3,link:v.link||""});});});});
  return out;
}
function jobTasks(){return S.edjobs.map(j=>({id:"j~"+j.id,virtual:true,job:true,jobId:j.id,projectId:j.projectId||"",team:"Editor",title:"★ "+(j.title||"งานตัดพิเศษ"),assigneeId:j.editorId||"",startDate:j.start||"",deadline:j.due||"",status:j.s||"todo",priority:3}));}
function ALLT(){return S.tasks.concat(virtualTasks(),jobTasks());}
function findTask(id){return id&&id.startsWith("o~")?virtualTasks().find(t=>t.id===id):id&&id.startsWith("j~")?jobTasks().find(t=>t.id===id):S.tasks.find(t=>t.id===id);}
function orderPeople(o){const R={};if(!o)return R;ORDER.forEach(g=>{const L=[];const a=(o[g.sec]||{}).assignee;if(a)L.push(a);if(g.sec==="editor")Object.keys(SPLIT).forEach(k=>{const x=partAs(o,k);if(x)L.push(x);});R[g.team]=[...new Set((R[g.team]||[]).concat(L))];});return R;}
function orderProgress(o){const r={d:0,t:0,left:{}};if(!o)return r;
  ORDER.forEach(g=>g.items.forEach(it=>{if(!it.st)return;const v=oget(o,g.sec,it.k),st=v.s||"todo";if(st==="na")return;r.t++;if(st==="done")r.d++;else r.left[g.team]=(r.left[g.team]||0)+1;}));return r;}
function setting(id){return S.settings.find(x=>x.id===id)||{};}
function tpl(){const d=setting("editorTpl"),r={...DEF_TPL};Object.keys(DEF_TPL).forEach(k=>{const v=Number(d[k]);if(Number.isFinite(v)&&v>=0)r[k]=v;});["cut","spot","sub","teaser","online"].forEach(k=>{if(r[k]<1)r[k]=1;});return r;}
function holidayList(){const l=setting("holidays").list;return Array.isArray(l)?l.filter(h=>h&&h.date):[];}
function holSet(){return new Set(holidayList().map(h=>h.date));}
function isoAdd(iso,n){const d=new Date(iso+"T00:00:00");d.setDate(d.getDate()+n);return isoOf(d);}
function isWork(iso,H){const dw=new Date(iso+"T00:00:00").getDay();return dw!==0&&dw!==6&&!H.has(iso);}
function nextWork(iso,H){let i=0;while(!isWork(iso,H)&&i++<60)iso=isoAdd(iso,1);return iso;}
function prevWork(iso,H){let i=0;while(!isWork(iso,H)&&i++<60)iso=isoAdd(iso,-1);return iso;}
function addWork(iso,n,H){let d=iso;while(n>0){d=isoAdd(d,1);if(isWork(d,H))n--;}return d;}
function subWork(iso,n,H){let d=iso;while(n>0){d=isoAdd(d,-1);if(isWork(d,H))n--;}return d;}
function wdBetween(a,b,H){let n=0,d=a,i=0;while(d<b&&i++<800){d=isoAdd(d,1);if(isWork(d,H))n++;}return n;}
function planFrom(start,client,par,D,spotDL){const T=D?{...tpl(),...D}:tpl(),H=holSet();const s=nextWork(start,H);
  let cutEnd=addWork(s,T.cut-1,H),spS=addWork(cutEnd,1,H),spE=addWork(spS,T.spot-1,H),spotIn=false;
  if(spotDL&&spE>spotDL){spS=subWork(prevWork(spotDL,H),Math.max(0,T.spot-1),H);if(spS<s)spS=s;spE=addWork(spS,T.spot-1,H);cutEnd=addWork(s,T.cut+T.spot-1,H);spotIn=true;}
  const tS=addWork(spE>cutEnd?spE:cutEnd,1,H),tE=addWork(tS,T.teaser-1,H),cpEnd=addWork(tE,T.cp,H),perEnd=addWork(cpEnd,T.per,H),clEnd=client?addWork(perEnd,T.client,H):perEnd;
  const subS=par?addWork(cutEnd,1,H):addWork(clEnd,1,H),subE=addWork(subS,T.sub-1,H),afterSub=par?(subE>clEnd?subE:clEnd):subE,oS=addWork(afterSub,1,H),oE=addWork(oS,T.online-1,H),dS=oS,dE=oE;
  return {spotT:spotDL||"",spotIn,start:s,cutEnd,spS,spE,cpEnd,perEnd,clEnd:client?clEnd:"",fullDue:clEnd,subS,subE,tS,tE,oS,oE,dS,dE,par:!!par,total:wdBetween(s,oE,H)+1};}
function tapeDue(air,tape){if(tape)return {wed:tape,thu:tape,fixed:true};let w=isoAdd(air,-1),i=0;while(new Date(w+"T00:00:00").getDay()!==3&&i++<8)w=isoAdd(w,-1);const th=isoAdd(w,1);return {wed:w,thu:th<air?th:w};}
function spotTarget(air,spot){if(spot)return spot;const T=tpl(),H=holSet();return prevWork(isoAdd(tapeDue(air).wed,-T.spotLead),H);}
function teaserTarget(air){const H=holSet();return prevWork(isoAdd(air,-TEASER_LATE),H);}
function teaserEarliest(air){return isoAdd(air,-TEASER_EARLY);}
function earliestCut(shoot){if(!shoot)return "";const T=tpl(),H=holSet();return T.afterShoot>0?addWork(shoot,T.afterShoot,H):nextWork(shoot,H);}
function consOf(p){const tt=null;return {internal:(p&&p.dueDate)||"",per:(p&&p.perDate)||"",spot:(p&&p.spotDate)||"",T:tt};}
function cutStartOf(p){if(!p)return "";const e=(orderOf(p.id)||{}).editor||{};return (e.full||{}).start||p.startDate||"";}
function internalDateOf(p){if(!p)return "";if(p.dueDate)return p.dueDate;return cpDateE((orderOf(p.id)||{}).editor);}
function perDateOf(p){if(!p)return "";if(p.perDate)return p.perDate;return perDateE((orderOf(p.id)||{}).editor);}
function reviewWarn(p,getDue){const w=[];if(!p)return w;const fd=getDue("full"),cd=getDue("cmCP");
  if(p.dueDate&&fd&&fd>p.dueDate)w.push("ตัด Full VDO เสร็จ "+fmtD(fd)+" ไม่ทันส่งตรวจ C&P "+fmtD(p.dueDate));
  if(p.perDate&&cd&&cd>p.perDate)w.push("ส่งตรวจ C&P เสร็จ "+fmtD(cd)+" ไม่ทันส่งตรวจพี่เปอร์ "+fmtD(p.perDate));return w;}
function tapeDateOf(p){return p?(p.tapeDate||(p.airDate?tapeDue(p.airDate).wed:"")):"";}
function planBack(air,client,shoot,par,tape,cons,from,fwdStart){
  if(!air)return fwdStart?planFrom(fwdStart,client,false):null;
  cons=cons||{};const TO=cons.T&&typeof cons.T==="object"?cons.T:null;const T=TO?{...tpl(),...TO}:tpl(),H=holSet();const F=new Set();
  const free=d=>isWork(d,H)&&!F.has(d);
  const nextFree=d=>{let i=0;while(!free(d)&&i++<400)d=isoAdd(d,1);return d;};
  const prevFree=d=>{let i=0;while(!free(d)&&i++<400)d=isoAdd(d,-1);return d;};
  const addFree=(d,n)=>{let i=0;while(n>0&&i++<800){d=isoAdd(d,1);if(free(d))n--;}return d;};
  const subFree=(d,n)=>{let i=0;while(n>0&&i++<800){d=isoAdd(d,-1);if(free(d))n--;}return d;};
  const cntFree=(a,b)=>{let n=0,d=a,i=0;while(d<=b&&i++<800){if(free(d))n++;d=isoAdd(d,1);}return n;};
  const mark=(a,b)=>{let d=a,i=0;while(d<=b&&i++<60){if(isWork(d,H))F.add(d);d=isoAdd(d,1);}};
  // fixed: SPOT, Teaser
  const spotT=spotTarget(air,cons.spot),spE=prevWork(spotT,H),spS=subWork(spE,T.spot-1,H);mark(spS,spE);
  let tE=prevWork(teaserTarget(air),H),g=0;while(F.has(tE)&&g++<30)tE=prevWork(isoAdd(tE,-1),H);const tS=(()=>{let d=tE,n=T.teaser-1,i=0;while(n>0&&i++<60){d=isoAdd(d,-1);if(free(d))n--;}return d;})();mark(tS,tE);
  const td=tapeDue(air,tape),last=isWork(td.wed,H)?td.wed:(isWork(td.thu,H)?td.thu:prevWork(td.wed,H)),lastThu=prevWork(td.thu,H);
  const D={cp:T.cp,per:T.per,client:client?T.client:0,sub:T.sub,online:T.online};const chainLen=()=>D.cp+D.per+D.client+D.sub+D.online;
  // full end
  let fE,fBy;
  if(cons.internal){fE=prevFree(cons.internal);fBy="internal";}
  else{fE=subFree(prevFree(last),chainLen());fBy="tape";if(cons.per){const pb=subFree(prevFree(cons.per),D.cp);if(pb<fE)fE=pb;}}
  const ec=earliestCut(shoot),floor=[ec||"",from||""].sort().pop();
  let start,cut,ideal=subFree(fE,T.cut-1),squeeze=0,floorBy="";const compressed=[];let short=0;
  if(fwdStart){start=nextFree(fwdStart);if(cons.internal&&fE>=start)cut=cntFree(start,fE);else{cut=T.cut;fE=addFree(start,T.cut-1);}}
  else if(floor&&ideal<floor){start=nextFree(floor);
    if(fBy==="tape"&&!TO){const recalc=()=>{fE=subFree(prevFree(last),chainLen());if(cons.per){const pb=subFree(prevFree(cons.per),D.cp);if(pb<fE)fE=pb;}};
      for(const [k,mn] of [["sub",1],["online",1],["cp",1],["per",1],["client",1]]){if(!D[k])continue;const was=D[k];while(D[k]>mn&&(fE<start||cntFree(start,fE)<6)){D[k]--;recalc();}if(D[k]<was)compressed.push(FIT_LABEL[k]+" "+T[k]+"→"+D[k]+" วัน");}}cut=fE>=start?cntFree(start,fE):0;squeeze=T.cut-cut;floorBy=(ec&&ec>=(from||""))?"shoot":"today";
    if(cut<1){cut=1;fE=start;}if(cut<T.cut)compressed.push(FIT_LABEL.cut+" "+T.cut+"→"+cut+" วัน");{const mc=TO?Math.min(T.cut,4):4;if(cut<mc)short+=mc-cut;}}
  else{start=ideal;cut=T.cut;}
  // chain after full
  const perEnd0=cons.per&&cons.internal?prevFree(cons.per):"";
  const build=()=>{const o={};let d=fE;[["cp","cp"],["per","per"],["client","client"],["sub","sub"],["online","online"]].forEach(([k])=>{if(!D[k]){o[k]=["",""];return;}let a=addFree(d,1),b=addFree(a,D[k]-1);if(k==="cp"&&perEnd0&&perEnd0>b){b=perEnd0;a=subFree(b,D[k]-1);if(a<=d)a=addFree(d,1);}o[k]=[a,b];d=b;});o.end=d;return o;};
  let C=build();
  for(const [k,mn] of (TO?[]:[["sub",1],["online",1],["cp",1],["per",1],["client",1]])){if(C.end<=lastThu)break;if(!D[k]||D[k]<=mn)continue;const was=D[k];while(D[k]>mn&&C.end>lastThu){D[k]--;C=build();}if(D[k]<was){const lb=FIT_LABEL[k]+" ";const i=compressed.findIndex(x=>x.startsWith(lb));const t=lb+T[k]+"→"+D[k]+" วัน";if(i>=0)compressed[i]=t;else compressed.push(t);}}
  if(C.end>lastThu)short+=wdBetween(lastThu,C.end,H);
  const cpEnd=D.cp?C.cp[1]:fE,perEnd=D.per?C.per[1]:cpEnd,clEnd=D.client?C.client[1]:perEnd;
  const dE=[C.end,tE,spE].sort().pop(),s0=[start,spS,tS].sort()[0];
  return {anchored:true,custom:!!TO,eff:{cut:cut,spot:T.spot,teaser:T.teaser,cp:D.cp,per:D.per,client:D.client,sub:D.sub,online:D.online},air,fBy,spotT,spotIn:spS>=start&&spS<=fE,start,cutEnd:fE,cut,spS,spE,tS,tE,cpS:D.cp?C.cp[0]:"",cpEnd,perS:D.per?C.per[0]:"",perEnd,clS:D.client?C.client[0]:"",clEnd:D.client?clEnd:"",fullDue:clEnd,subS:C.sub[0],subE:C.sub[1],oS:C.online[0],oE:C.online[1],dS:C.online[0],dE,
    total:wdBetween(s0,dE,H)+1,compressed,short,squeeze,ideal,floorBy,ec,shoot,D};}
function planToEditor(pl){const H=holSet(),nx=d=>addWork(d,1,H);
  if(pl.anchored)return {full:{start:pl.start,end:pl.perEnd||pl.cpEnd||pl.cutEnd,due:pl.air},spot:{start:pl.spS,due:pl.spE},teaser:{start:pl.tS,due:pl.tE},cmCP:{start:"",due:pl.cutEnd},cmPer:{start:"",due:pl.cpEnd},cmClient:{start:pl.clS,due:pl.clS?pl.clEnd:""},subtitle:{start:pl.subS,due:pl.subE},online:{start:pl.oS,due:pl.oE}};
  return {full:{start:pl.start,due:pl.cutEnd},spot:{start:pl.spS,due:pl.spE},teaser:{start:pl.tS,due:pl.tE},
    cmCP:pl.cpEnd>pl.tE?{start:nx(pl.tE),due:pl.cpEnd}:{start:"",due:""},cmPer:pl.perEnd>pl.cpEnd?{start:nx(pl.cpEnd),due:pl.perEnd}:{start:"",due:""},
    cmClient:pl.clEnd&&pl.clEnd>pl.perEnd?{start:nx(pl.perEnd),due:pl.clEnd}:{start:"",due:""},
    subtitle:{start:pl.subS,due:pl.subE},online:{start:pl.oS,due:pl.oE}};}
function planWarn(pl,air,shoot,tape,spot){const w=[];const ec=earliestCut(shoot);
  if(ec&&pl.start<ec)w.push("เริ่มตัดก่อนถ่ายทำเสร็จไม่ได้ (ถ่ายทำ "+fmtD(shoot)+") เริ่มตัดได้เร็วสุด "+fmtD(ec));
  if(pl.squeeze)w.push((pl.floorBy==="shoot"?"ถ่ายทำ "+fmtD(pl.shoot)+" จึงเริ่มตัดได้ "+fmtD(pl.start):"เริ่มตัดได้ "+fmtD(pl.start))+" (สูตรปกติต้องเริ่ม "+fmtD(pl.ideal)+") — "+(pl.short?"บีบเวลาเต็มที่แล้วยังขาด "+pl.short+" วันทำงาน":"บีบเวลาให้แล้ว: "+pl.compressed.join(", ")));if(pl.start<todayISO())w.push("วันเริ่มตัดอยู่ก่อนวันนี้ ("+fmtD(pl.start)+")");if(pl.anchored&&!pl.squeeze&&pl.cut<tpl().cut)w.push("ตัด Full VDO ได้ "+pl.cut+" วันทำงาน (สูตร "+tpl().cut+" วัน) ก่อนวันส่งตรวจ C&P");if(pl.anchored&&ec&&pl.spS<ec)w.push("วันตัด SPOT "+fmtD(pl.spS)+" อยู่ก่อนเริ่มตัดได้ (ถ่ายทำ "+fmtD(shoot)+")");if(pl.anchored&&air&&pl.tS<pl.start)w.push("Teaser ต้องเสร็จก่อนเริ่มตัด Full VDO ตรวจวันถ่ายทำ/วันออกอากาศ");if(air){if(pl.tE>teaserTarget(air))w.push("Teaser ส่งไม่ทันโปรโมท ต้องเสร็จภายใน "+fmtD(teaserTarget(air))+" (5–7 วันก่อนออกอากาศ)");if(pl.tE<teaserEarliest(air))w.push("Teaser เสร็จ "+fmtD(pl.tE)+" เร็วกว่า 7 วันก่อนออกอากาศ (ติดวันหยุด)");if(pl.spE>spotTarget(air,spot))w.push("SPOT ส่งไม่ทัน ต้องส่งภายใน "+fmtD(spotTarget(air,spot))+" (พุธสัปดาห์ก่อนออกอากาศ)");const td=tapeDue(air,tape);if(pl.dE>td.thu)w.push(td.fixed?"ส่งเทปไม่ทัน ต้องส่งเทป "+fmtD(td.wed):"ส่งเทปไม่ทัน ต้องส่งวันพุธ "+fmtD(td.wed)+" หรืออย่างช้าวันพฤหัส "+fmtD(td.thu));else if(pl.dE>td.wed)w.push("เสร็จวันพฤหัส "+fmtD(td.thu)+" ซึ่งเป็นวันส่งช้าสุด ไม่มีเวลาเผื่อ");}return w;}
function planRows(pl,client){
  if(pl.anchored){const R=[["ตัด Full VDO (รวมแก้ตามคอมเมนต์)",pl.start,pl.perEnd||pl.cpEnd||pl.cutEnd],["ส่งตรวจ C&P",pl.cutEnd,pl.cutEnd],["ส่งตรวจพี่เปอร์",pl.cpEnd,pl.cpEnd],["ตัด SPOT (Fix วันส่ง "+fmtD(pl.spotT)+")",pl.spS,pl.spE],["Teaser (เสร็จก่อนออกอากาศ 5–7 วัน)",pl.tS,pl.tE]];
if(client&&pl.clS)R.push(["แก้ Comment ลูกค้า",pl.clS,pl.clEnd]);
    R.push(["ใส่ Subtitle",pl.subS,pl.subE],["ชิ้นงาน Online",pl.oS,pl.oE]);return R.sort((a,b)=>a[1].localeCompare(b[1]));}
  const rows=[["ตัด Full VDO",pl.start,pl.cutEnd],["ตัด SPOT (ส่งภายใน "+(pl.spotT?fmtD(pl.spotT):"พุธสัปดาห์ก่อนออกอากาศ")+(pl.spotIn?" · แทรกระหว่างตัด Full":"")+")",pl.spS,pl.spE],["Teaser (ส่งล่วงหน้า "+tpl().teaserLead+" วัน)",pl.tS,pl.tE],["ส่งตรวจ C&P",pl.tE,pl.cpEnd,1],["ส่งตรวจพี่เปอร์",pl.cpEnd,pl.perEnd,1]];
  if(client)rows.push(["แก้ Comment ลูกค้า",pl.perEnd,pl.clEnd,1]);
  rows.push(["ใส่ Subtitle",pl.subS,pl.subE],["ชิ้นงาน Online",pl.oS,pl.oE]);
  const H=holSet();return rows.filter(r=>!(r[3]&&r[1]===r[2])).map(r=>[r[0],r[3]?addWork(r[1],1,H):r[1],r[2]]);}
function partAs(o,k){const e=(o&&o.editor)||{},v=e[k]||{};return v.as&&v.as!==e.assignee&&v.s!=="na"?v.as:"";}
function edNew(e){e=e||{};return !!((e.full||{}).end)||(!!(e.cmCP||{}).due&&!(e.cmCP||{}).start);}
function fullEnd(e,p){e=e||{};const f=e.full||{};if(f.end)return f.end;if(edNew(e)||(p&&p.airDate&&f.due===p.airDate))return [(e.cmPer||{}).due,(e.cmCP||{}).due].filter(Boolean).sort().pop()||f.start||"";return f.due||"";}
function cpDateE(e){e=e||{};return edNew(e)?(e.cmCP||{}).due||"":(e.full||{}).due||"";}
function perDateE(e){e=e||{};return edNew(e)?(e.cmPer||{}).due||"":(e.cmCP||{}).due||"";}
function edBar(o,mainOnly){const e=o.editor||{};const pp=project(o.id);let s="",d="";ED_KEYS.forEach(k=>{if(mainOnly&&SPLIT[k]&&partAs(o,k))return;const v=e[k]||{};if(v.start&&(!s||v.start<s))s=v.start;const end=k==="full"?fullEnd(e,pp):(v.due||v.start);if(end&&(!d||end>d))d=end;});return s&&d?{s,d}:null;}
function editorBars(){const out=[];S.orders.forEach(o=>{const p=project(o.id);if(!p)return;const b=edBar(o,true);if(b)out.push({o,p,s:b.s,d:b.d<b.s?b.s:b.d,as:(o.editor||{}).assignee||""});Object.keys(SPLIT).forEach(k=>{const oa=partAs(o,k),v=(o.editor||{})[k]||{};if(oa&&v.start){const d=v.due||v.start;out.push({o,p,part:k,s:v.start,d:d<v.start?v.start:d,as:oa});}});});return out;}
function scheduledProjects(){return S.projects.filter(p=>edBar(orderOf(p.id)||{})).sort((a,b)=>(a.airDate||"9999").localeCompare(b.airDate||"9999")||String(a.name).localeCompare(String(b.name),"th"));}
function tapeRisk(p){
  if(!p||!p.airDate||p.status==="ส่งงานแล้ว")return null;
  const o=orderOf(p.id),e=(o&&o.editor)||{},client=(p.tapeType||"normal")==="client",td=tapeDue(p.airDate,p.tapeDate),ec=earliestCut(p.shootDate),today=todayISO();
  const has=ED_KEYS.some(k=>(e[k]||{}).start);
  if(has&&ED_KEYS.every(k=>{const v=e[k]||{};return !v.start||v.s==="done"||v.s==="na";}))return null;
  const floor=[today,ec||""].sort().pop(),f=e.full||{},behind=has&&(f.s||"todo")==="todo"&&f.start&&f.start<floor;
  if(has){const b=edBar(o);const end=b?b.d:"";if(!end)return null;const lvl=end>td.thu?"late":end>td.wed?"tight":null;if(!lvl)return null;
    const fit=planBack(p.airDate,client,p.shootDate,false,p.tapeDate,consOf(p),today);return {lvl,end,td,fit,cur:true};}
  const pl=planBack(p.airDate,client,p.shootDate,false,p.tapeDate,consOf(p),today);
  if(pl.short)return {lvl:"late",end:pl.dE,td,fit:pl};
  if(pl.compressed&&pl.compressed.length)return {lvl:"tight",end:pl.dE,td,fit:pl,squeezed:true};
  return null;
}
function riskText(r){if(!r)return "";const f=r.fit||{};
  if(r.cur){let t=(r.lvl==="late"?"คิวปัจจุบันตัดเสร็จ "+fmtD(r.end)+" ไม่ทันส่งเทป "+fmtD(r.td.wed):"คิวปัจจุบันเสร็จวันพฤหัส "+fmtD(r.end)+" ไม่มีเวลาเผื่อ");
    return t+(f.short?" · บีบเวลาเต็มที่ก็ยังขาด "+f.short+" วันทำงาน":" · เปิดใบงานแล้วกด \"นับย้อนจากวันออกอากาศ\" ระบบจะบีบเวลาให้พอดี"+(f.compressed&&f.compressed.length?" ("+f.compressed.join(", ")+")":""));}
  if(r.lvl==="late")return "เวลาไม่พอ: บีบเวลาเต็มที่แล้วยังขาด "+f.short+" วันทำงาน (ต้องส่งเทป "+fmtD(r.td.wed)+")";
  return "เวลาน้อย ระบบบีบเวลาให้: "+(f.compressed||[]).join(", ");}
function jobDue(start,days){const H=holSet();const s=nextWork(start,H);return addWork(s,Math.max(1,days)-1,H);}
function edLoads(){
  const L=editorBars().map(b=>({kind:b.part||"order",id:b.p.id,as:b.as,s:b.s,d:b.d,label:(b.part?SPLIT[b.part].sh+" · ":"")+b.p.name}));
  S.edjobs.forEach(j=>{if(j.start&&j.due&&(j.s||"todo")!=="done")L.push({kind:"job",id:j.id,as:j.editorId||"",s:j.start,d:j.due,label:"★ "+(j.title||"งานตัดพิเศษ")});});
  return L;
}
function edConflicts(as,s,d,ex){if(!as||!s||!d)return [];return edLoads().filter(l=>l.as===as&&!(ex&&l.kind===ex.kind&&l.id===ex.id)&&!(l.d<s||l.s>d));}
function cascadeData(e,H){const T=tpl(),wd=(a,b)=>a&&b&&b>=a?wdBetween(a,b,H):0;
  const shift=(k,prevEnd)=>{const v=e[k];if(!v||!v.start||v.s==="na"||!prevEnd||v.start>prevEnd)return v&&(v.due||v.start);const len=wd(v.start,v.due);v.start=nextWork(isoAdd(prevEnd,1),H);v.due=addWork(v.start,len,H);return v.due;};
  const per=(e.cmPer||{}).due,cp=(e.cmCP||{}).due;if(e.full&&(per||cp)){const need=addWork(per||cp,Math.max(1,per?T.per:T.cp),H);if(!e.full.end||e.full.end<need)e.full.end=need;}
  let end=(e.full||{}).end||per||cp;if(e.cmClient&&e.cmClient.s!=="na")end=shift("cmClient",end)||end;end=shift("subtitle",end)||end;shift("online",(e.subtitle||{}).due||end);return e;}
  function lightSyncPatch(o, p) {
    if (!o || !o.editor || !edBar(o) || !p) return null; const H = holSet(), e = clone(o.editor);
    if (!edNew(e)) { e.full = { ...(e.full || {}), end: fullEnd(e, p) }; const c0 = cpDateE(o.editor), p0 = perDateE(o.editor); e.cmCP = { ...(e.cmCP || {}), start: "", due: c0 }; e.cmPer = { ...(e.cmPer || {}), start: "", due: p0 }; }
    let ch = false; const set = (k, v) => { e[k] = e[k] || {}; if (v && e[k].due !== v) { e[k].due = v; ch = true; } };
    if (p.airDate && (e.full || {}).due !== p.airDate) { e.full = e.full || {}; e.full.due = p.airDate; ch = true; }
    set("cmCP", p.dueDate); set("cmPer", p.perDate);
    if (p.spotDate && e.spot && e.spot.due !== p.spotDate) { const len = e.spot.start && e.spot.due ? wdBetween(e.spot.start, e.spot.due, H) : 0; e.spot.due = p.spotDate; e.spot.start = subWork(p.spotDate, len, H); ch = true; }
    if (!ch) return null; cascadeData(e, H); const pt = {};
    ["full", "spot", "teaser", "cmCP", "cmPer", "cmClient", "subtitle", "online"].forEach(k => { if (e[k]) pt[k] = { start: e[k].start || "", due: e[k].due || "", ...(k === "full" ? { end: e[k].end || "" } : {}) }; }); pt.autoPlan = false;
    return pt;
  }
  /* ---------- saving: everything the board can change goes through here ---------- */
  const find = (col, id) => S[col].find(x => x.id === id) || null;
  /** ctl.base = the record as it was when the form opened (null = new), ctl.initial = what the
   * untouched form would have saved, ctl.force = overwrite someone else's newer value. */
  async function put(col, obj, ctl) {
    const c = ctl || {}, id = obj.id || uid(), base = c.base !== undefined ? c.base : find(col, id);
    const { id: _, ...body } = obj;
    const saved = { id, ...(await store.save(col, id, body, { base, initial: c.initial, force: c.force })).data };
    if (col === "orders") await syncCrew(id, base, saved);
    return saved;
  }
  async function save(col, obj, ctl) { return (await put(col, obj, ctl)).id; }
  async function patchDoc(col, id, obj) {
    const old = find(col, id), saved = { id, ...(await store.update(col, id, { ...obj, updatedAt: new Date().toISOString() })).data };
    if (col === "orders") await syncCrew(id, old, saved);
    return saved;
  }
  const remove = (col, id) => store.remove(col, id);

  /* crew <-> ใบงาน people sync */
  async function syncCrew(pid, oldO, newO) {
    if (!project(pid)) return;
    const A = orderPeople(oldO), B = orderPeople(newO);
    await store.change("projects", pid, p => {
      if (!p) return undefined;
      const crew = { ...(p.crew || {}) }; let ch = false;
      TEAMS.forEach(tm => {
        const k = tm.key, cur = Array.isArray(crew[k]) ? crew[k].slice() : [], rm = (A[k] || []).filter(x => !(B[k] || []).includes(x)), ad = (B[k] || []).filter(x => !cur.includes(x));
        const nx = cur.filter(x => !rm.includes(x)).concat(ad);
        if (nx.length !== cur.length || nx.some((x, i) => x !== cur[i])) { crew[k] = nx; ch = true; }
      });
      return ch ? { ...p, crew, updatedAt: new Date().toISOString() } : p;
    });
  }
  /* one-time entry: a project creates its ใบงาน automatically */
  async function ensureOrder(pid, p) {
    if (!p || !pid || orderOf(pid)) return;
    const crew = p.crew || {}, data = { projectId: pid }, now = new Date().toISOString();
    ORDER.forEach(g => { data[g.sec] = { assignee: (crew[g.team] || [])[0] || "" }; });
    await store.change("orders", pid, o => o || { ...data, createdAt: now, updatedAt: now });
    say("สร้างใบงานให้แล้ว · กรอกวันในส่วน Editor เพื่อวางคิวคนตัด");
  }
  async function syncOrderFromCrew(pid, crew) {
    const o = orderOf(pid); if (!o) return; const pt = {};
    ORDER.forEach(g => {
      const L = (crew && crew[g.team]) || [], sd = o[g.sec] || {}, a = sd.assignee || ""; let na = a; if (a && !L.includes(a)) na = L[0] || ""; if (!a && L.length) na = L[0];
      const sp = {}; if (na !== a) sp.assignee = na;
      if (g.sec === "editor") Object.keys(SPLIT).forEach(k => { const x = (sd[k] || {}).as; if (x && (!L.includes(x) || x === na)) sp[k] = { as: "" }; });
      if (Object.keys(sp).length) pt[g.sec] = sp;
    });
    if (Object.keys(pt).length) await patchDoc("orders", pid, pt);
  }
  /* sync anchor dates editor -> project */
  async function syncProjectFromEditor(pid, ed) {
    const p = project(pid); if (!p || !ed) return false; const pt = {};
    (edNew(ed) ? [["cmCP", "dueDate"], ["cmPer", "perDate"], ["spot", "spotDate"]] : ANCH).forEach(([k, f]) => {
      const v = ed[k] || {}; if (v.s === "na" || !v.due) return;
      if (v.due !== (p[f] || "")) { if (f === "spotDate" && !p.spotDate && p.airDate && v.due === spotTarget(p.airDate, "")) return; pt[f] = v.due; }
    });
    if (!Object.keys(pt).length) return false;
    await patchDoc("projects", pid, pt); return true;
  }
  /* copy project milestone dates into the editor queue + push following work if overlapping */
  async function lightSync(pid, p) {
    const pt = lightSyncPatch(orderOf(pid), p); if (!pt) return;
    await patchDoc("orders", pid, { editor: pt }); say("อัปเดตคิว Editor ตามวันในโปรเจกต์");
  }

  /* --- what people (and later an agent) can do --- */
  async function saveProject(rec, ctl) {
    const c = ctl || {}, p = c.base !== undefined ? c.base : rec.id ? find("projects", rec.id) : null;
    const full = { ...(p || { status: "Pre-production", tapeType: "normal", crew: {} }), ...rec }, v = (o, k) => o[k] || (k === "tapeType" ? "normal" : "");
    const airCh = !!p && ["airDate", "shootDate", "tapeDate", "dueDate", "spotDate", "perDate", "tapeType"].some(k => v(full, k) !== v(p, k));
    const crewOfRec = o => TEAMS.map(tm => (o.crew || {})[tm.key] || []), crewCh = !!p && !same(crewOfRec(full), crewOfRec(p));
    const saved = await put("projects", full, { ...c, base: p });
    if (!p || c.initial) await ensureOrder(saved.id, saved); // new, or saved from its form
    if (crewCh) await syncOrderFromCrew(saved.id, saved.crew);
    if (airCh) await lightSync(saved.id, saved);
    return saved.id;
  }
  /** Deletes a project with its ใบงาน, tasks, episodes and special jobs. */
  async function deleteProject(pid) {
    if (orderOf(pid)) await remove("orders", pid);
    for (const col of ["tasks", "episodes", "edjobs"]) for (const x of S[col].filter(x => x.projectId === pid)) await remove(col, x.id);
    await remove("projects", pid);
  }
  async function saveOrder(pid, data, ctl) {
    const c = ctl || {}, base = c.base !== undefined ? c.base : orderOf(pid) || null, old = (base && base.editor) || {};
    const saved = await put("orders", { id: pid, projectId: pid, ...data }, { ...c, base }), ed = saved.editor || {};
    const at = (e, k, x) => (e[k] || {})[x] || "";
    const ch = ["cmCP", "cmPer", "spot", "full"].some(k => at(ed, k, "due") !== at(old, k, "due")) || at(ed, "full", "start") !== at(old, "full", "start");
    if (ch && edBar(saved)) {
      let sy = await syncProjectFromEditor(pid, ed);
      // The air date shown in the form comes from the project; send it back only if it was changed here.
      const air = at(ed, "full", "due"), p = project(pid), was = c.initial ? at(c.initial.editor || {}, "full", "due") : at(old, "full", "due");
      if (p && air && air !== was && air !== (p.airDate || "")) { await patchDoc("projects", pid, { airDate: air }); sy = true; }
      say("บันทึกแล้ว · คิว Editor อัปเดตตามใบงาน" + (sy ? " · วันส่งตรวจ/SPOT ในโปรเจกต์อัปเดตด้วย" : ""));
    }
    return pid;
  }
  /** Status or other fields of one piece of work in a ใบงาน. */
  function setOrderItem(pid, sec, key, patch) {
    const g = ORDER.find(x => x.sec === sec), it = g && g.items.find(x => x.k === key);
    if (!it) throw new BoardError("invalid", "unknown ใบงาน item " + sec + "." + key);
    if (patch.s !== undefined && !["todo", "doing", "done", "na"].includes(patch.s)) throw new BoardError("invalid", "unknown status " + patch.s);
    return saveOrder(pid, { [sec]: { [key]: patch } });
  }
  function saveTask(rec, ctl) { return save("tasks", rec.status === "done" ? { ...rec, progress: 100 } : rec, ctl); }
  function saveJob(rec, ctl) {
    const days = Math.max(1, Number(rec.days) || 1), start = nextWork(rec.start, holSet());
    return save("edjobs", { ...rec, days, start, due: jobDue(start, days) }, ctl);
  }
  function setStep(epId, key, s) { const at = new Date().toISOString(); return patchDoc("episodes", epId, { steps: { [key]: { s, at } } }); }
  /** Puts a computed plan (planBack) into the editor queue and the project's review dates. */
  async function scheduleEditor(pid, pl, as) {
    const p = project(pid), ed = (orderOf(pid) || {}).editor || {}, nx = planToEditor(pl), editor = { assignee: as || ed.assignee || "", autoPlan: false };
    ED_KEYS.forEach(k => { editor[k] = { ...nx[k] }; });
    if ((p.tapeType || "normal") !== "client") editor.cmClient.s = "na";
    const saved = await put("orders", { id: pid, projectId: pid, editor }); await syncProjectFromEditor(pid, saved.editor);
  }
  async function clearQueue(pid) {
    if (!orderOf(pid)) return; const patch = { autoPlan: false }; ED_KEYS.forEach(k => { patch[k] = { start: "", due: "" }; });
    patch.full.end = ""; // without this the bar's old end date stays behind
    await patchDoc("orders", pid, { editor: patch }); say('ล้างคิวแล้ว เทปกลับไปอยู่ในรายการ "ยังไม่ได้วางคิว"');
  }
  /** Moves a whole editor queue by calendar days and/or to another editor (null = same). */
  async function shiftQueue(pid, shift, toEditor) {
    const o = orderOf(pid), bar = o && edBar(o, true); if (!bar) return;
    const ed = o.editor || {}, H = holSet(), oldS = bar.s, asC = !!toEditor && toEditor !== (ed.assignee || ""); if (!shift && !asC) return;
    let newS = shift ? nextWork(isoAdd(oldS, shift), H) : oldS, note = ""; const ec = earliestCut((project(pid) || {}).shootDate);
    if (shift && ec && newS < ec) { newS = ec; note = " · เริ่มตัดก่อนถ่ายทำเสร็จไม่ได้ จึงเริ่ม " + fmtD(ec) + " แทน"; }
    const mv = d => d ? (d < oldS ? d : addWork(newS, wdBetween(oldS, d, H), H)) : d, patch = {};
    if (shift) {
      const nw = edNew(ed);
      ED_KEYS.forEach(k => { const v = ed[k]; if (!v || !(v.start || v.due)) return; patch[k] = { start: mv(v.start) || "", due: k === "full" && nw ? v.due || "" : mv(v.due) || "" }; if (k === "full" && nw) patch[k].end = mv(v.end || fullEnd(ed, project(pid))) || ""; });
      patch.autoPlan = false;
    }
    if (asC) patch.assignee = toEditor;
    const saved = await patchDoc("orders", pid, { editor: patch }), sy = shift ? await syncProjectFromEditor(pid, saved.editor) : false;
    say((asC ? "ย้ายไปให้ " + ((member(toEditor) || {}).name || "") + " " : "") + (shift ? "เลื่อนคิวเริ่ม " + fmtD(newS) : "") + (sy ? " · อัปเดตวันส่งตรวจ/SPOT ในโปรเจกต์แล้ว" : "") + note);
  }
  /** Same for the Subtitle or Online part when it has its own bar. */
  async function shiftPart(pid, part, shift, toEditor) {
    const o = orderOf(pid); if (!o) return; const ed = o.editor || {}, v = ed[part] || {}, H = holSet(), PL = SPLIT[part].sh, asC = !!toEditor && toEditor !== (v.as || ""); if (!shift && !asC) return;
    const pt = {}; if (shift) { const ns = nextWork(isoAdd(v.start, shift), H); pt.start = ns; pt.due = v.due ? addWork(ns, wdBetween(v.start, v.due, H), H) : ns; } if (asC) pt.as = toEditor === ed.assignee ? "" : toEditor;
    const prv = part === "online" ? (ed.subtitle || {}).due : [(ed.cmPer || {}).due, (ed.cmClient || {}).s !== "na" ? (ed.cmClient || {}).due : ""].filter(Boolean).sort().pop(), nxt = part === "subtitle" ? ed.online || {} : null;
    await patchDoc("orders", pid, { editor: { [part]: pt, ...(shift ? { autoPlan: false } : {}) } });
    say((asC ? (pt.as ? "ย้าย " + PL + " ไปให้ " + ((member(toEditor) || {}).name || "") : PL + " กลับไปอยู่กับคนตัดหลัก") + " " : "") + (shift ? "เลื่อน " + PL + " เริ่ม " + fmtD(pt.start) : "") + (pt.start && prv && pt.start <= prv ? " · ⚠ เริ่มก่อน" + (part === "online" ? " Subtitle" : "ส่งตรวจ") + "เสร็จ" : "") + (nxt && nxt.start && pt.due && pt.due >= nxt.start ? " · ⚠ ชนกับ Online" : ""));
  }
  async function shiftJob(id, shift, toEditor) {
    const j = find("edjobs", id); if (!j) return; const asC = !!toEditor && toEditor !== (j.editorId || ""); if (!shift && !asC) return;
    const ns = shift ? nextWork(isoAdd(j.start, shift), holSet()) : j.start, pt = { start: ns, due: jobDue(ns, j.days || 1) }; if (asC) pt.editorId = toEditor;
    const cf = edConflicts(asC ? toEditor : j.editorId, pt.start, pt.due, { kind: "job", id });
    await patchDoc("edjobs", id, pt); say((asC ? "ย้ายไปให้ " + ((member(toEditor) || {}).name || "") + " " : "") + "เริ่ม " + fmtD(ns) + (cf.length ? " · ⚠ ชนกับ " + cf.map(x => x.label).join(", ") : ""));
  }
  /** Moves one calendar entry ({ref,id,field}) to another day; project dates carry on to the queue. */
  async function moveEvent(ev, day) {
    if (ev.ref === "order") { await patchDoc("orders", ev.id, { creative: { reserve: { date: day } } }); say("เลื่อน Reserve ไปวันที่ " + fmtD(day)); return; }
    if (ev.ref === "proj") { await saveProject({ id: ev.id, [ev.field]: day }); }
    else await patchDoc(ev.ref === "ep" ? "episodes" : "queues", ev.id, { [ev.field]: day });
    say("เลื่อน" + (EVK[ev.kind] || "") + " ไปวันที่ " + fmtD(day));
  }
  /** Gives an unscheduled project to an editor from a start day (its other dates come next). */
  async function startQueue(pid, as, start) {
    if (orderOf(pid)) await patchDoc("orders", pid, { editor: { assignee: as, full: { start } } });
    else await save("orders", { id: pid, projectId: pid, editor: { assignee: as, full: { start } }, createdAt: new Date().toISOString() });
  }
  /* ---------- what a record may hold: used to check changes that don't come from a form ---------- */
  const FIELDS = {
    members: { name: "text!", team: "team!", role: "text", contact: "text" },
    projects: { name: "text!", status: PSTAT, tapeType: ["normal", "client"], tieIns: "texts", startDate: "day", shootDate: "day", airDate: "day", tapeDate: "day", spotDate: "day", dueDate: "day", perDate: "day", note: "text", crew: "crew", code: "text", client: "text" },
    tasks: { title: "text!", team: "team!", assigneeId: "members", deadline: "day", startDate: "day", priority: [1, 2, 3, 4], status: STATUSES.map(s => s.k), link: "link", note: "text", projectId: "projects", episodeId: "episodes", progress: "number", revisions: "number", type: "text" },
    edjobs: { title: "text!", start: "day!", days: "number", editorId: "members", projectId: "projects", s: ["todo", "doing", "done"], note: "text" },
    queues: { title: "text!", date: "day!", time: "time", place: "text", note: "text", cat: ["general", "yindee", "research", "meeting", "shootx"], mode: ["", "onsite", "online"], who: "texts", code: "text" },
    episodes: { projectId: "projects!", no: "number", tapeType: ["normal", "client"], shootDate: "day", airDate: "day", title: "text", link: "link", note: "text", steps: "steps" },
  };
  function itemFields(sec, it) {
    const r = {}; if (it.st) r.s = it.na || it.clientOnly ? ["todo", "doing", "done", "na"] : ["todo", "doing", "done"];
    if (it.text) r.text = "text"; if (it.link) r.link = "link"; if (it.date) r.date = "day"; if (it.mode) { r.mode = ["onsite", "online"]; r.meet = "link"; }
    if (it.dates) { r.start = "day"; r.due = "day"; if (it.dueL) r.end = "day"; } if (it.one) r.due = "day"; if (it.who) r.as = "members"; if (it.activity) { r.has = ["no", "yes"]; r.brief = "text"; }
    return r;
  }
  const orderFields = () => Object.fromEntries(ORDER.map(g => [g.sec, { assignee: "members", ...Object.fromEntries(g.items.map(it => [it.k, itemFields(g.sec, it)])) }]));
  /** Every problem with `rec` as a change to `col` (empty = fine). `fresh` = a new record. */
  function problems(col, rec, fresh) {
    const out = [], ids = c => id => S[c].some(x => x.id === id);
    const one = (at, rule, v) => {
      if (isObj(rule)) { if (!isObj(v)) { out.push(at + " must be an object"); return; } for (const k in v) if (rule[k]) one(at + "." + k, rule[k], v[k]); else out.push("unknown field " + at + "." + k + " (allowed: " + Object.keys(rule).join(", ") + ")"); return; }
      if (Array.isArray(rule)) { if (!rule.includes(v)) out.push(at + " must be one of: " + rule.join(", ")); return; }
      const must = rule.endsWith("!"), r = must ? rule.slice(0, -1) : rule, text = typeof v === "string";
      if (must && (v === "" || v === undefined || v === null)) { out.push(at + " is required"); return; }
      if (v === "" && !["number", "texts", "crew", "steps"].includes(r)) return; // "" clears a field
      if (r === "text") { if (!text || v.length > 5000) out.push(at + " must be text (5000 characters at most)"); }
      else if (r === "day") { if (!text || !isDay(v)) out.push(at + " must be a date like 2026-01-31"); }
      else if (r === "time") { if (!text || !/^([01]\d|2[0-3]):[0-5]\d$/.test(v)) out.push(at + " must be a time like 09:30"); }
      else if (r === "link") { if (!text || !/^https?:\/\/\S+$/.test(v)) out.push(at + " must be an http(s) link"); }
      else if (r === "number") { if (typeof v !== "number" || !Number.isFinite(v) || v < 0) out.push(at + " must be a number"); }
      else if (r === "team") { if (!TEAMS.some(t => t.key === v)) out.push(at + " must be one of: " + TEAMS.map(t => t.key).join(", ")); }
      else if (r === "texts") { if (!Array.isArray(v) || v.some(x => typeof x !== "string")) out.push(at + " must be a list of text"); }
      else if (r === "steps") { if (!isObj(v)) out.push(at + " must be an object"); else for (const k in v) if (!ALL_STEPS.some(x => x.key === k) || !isObj(v[k]) || !STEP_ST.some(x => x.k === v[k].s)) out.push(at + "." + k + " is not a known step with {s: " + STEP_ST.map(x => x.k).join("|") + "}"); }
      else if (r === "crew") { if (!isObj(v)) out.push(at + " must be an object of team -> list of member ids"); else for (const k in v) { if (!TEAMS.some(t => t.key === k)) out.push("unknown team " + k); else if (!Array.isArray(v[k])) out.push(at + "." + k + " must be a list"); else v[k].forEach(id => { const m = member(id); if (!m) out.push("no member with id " + id); else if (m.team !== k) out.push(m.name + " (" + id + ") is in team " + m.team + ", not " + k); }); } }
      else if (!text || !ids(r)(v)) out.push(at + ": no " + r + " record with id " + v);
    };
    if (col === "settings") { out.push("use the holidays or formula command for settings"); return out; }
    const rules = col === "orders" ? orderFields() : FIELDS[col]; if (!rules) return ["unknown collection " + col];
    for (const k in rec) if (k !== "id") { if (rules[k]) one(k, rules[k], rec[k]); else out.push("unknown field " + k + " (allowed: " + Object.keys(rules).join(", ") + ")"); }
    if (fresh) for (const k in rules) if (typeof rules[k] === "string" && rules[k].endsWith("!") && !(k in rec)) out.push(k + " is required");
    if (col === "orders") ORDER.forEach(g => g.items.forEach(it => { const v = { ...oget(orderOf(rec.id), g.sec, it.k), ...((rec[g.sec] || {})[it.k] || {}) }; if ((rec[g.sec] || {})[it.k] && v.start && v.due && v.due < v.start && !(g.sec === "editor" && it.k === "full")) out.push(g.sec + "." + it.k + ": due is before start"); }));
    return out;
  }
  const schema = () => ({ ...FIELDS, orders: orderFields() });
  /** Saves a checked change through the same path as the board's forms. */
  async function change(col, rec, fresh) {
    const bad = problems(col, rec, fresh); if (bad.length) throw new BoardError("invalid", bad.join("; "));
    if (!fresh && !find(col, rec.id)) throw new BoardError("gone", "no " + col + " record with id " + rec.id);
    const ctl = fresh ? { base: null } : {}, at = fresh ? { createdAt: new Date().toISOString() } : {};
    if (col === "projects") return saveProject({ ...rec, ...at }, ctl);
    if (col === "orders") { if (!project(rec.id)) throw new BoardError("gone", "no project with id " + rec.id + " (a ใบงาน has its project's id)"); const { id, ...data } = rec; return saveOrder(id, { ...data, ...at }, ctl); }
    if (col === "tasks") return saveTask({ ...(fresh ? { status: "todo", priority: 3, assigneeId: "", projectId: "", startDate: todayISO() } : {}), ...rec, ...at }, ctl);
    if (col === "edjobs") return saveJob({ ...(fresh ? { days: 1, s: "todo", editorId: "", projectId: "" } : find(col, rec.id)), ...rec, ...at }, ctl);
    if (col === "episodes" && rec.steps) { const now = new Date().toISOString(); rec = { ...rec, steps: Object.fromEntries(Object.entries(rec.steps).map(([k, v]) => [k, { s: v.s, at: now }])) }; }
    return save(col, { ...(fresh && col === "queues" ? { cat: "general" } : {}), ...rec, ...at }, ctl);
  }
  return { S, refresh, todayISO, find, TEAMS, STATUSES, STEP_GROUPS, ALL_STEPS, STEP_ST, TAPE, PRIOS, PSTAT, TH_M, TH_MF, TH_WD, EVK, ST3, STNA, ORDER, ED_KEYS, SPLIT, DEF_TPL, TPL_LABEL, FIT_LABEL, TEASER_LATE, ANCH, team, status, member, project, daysBetween, daysLeft, fmtD, isOpen, alertOf, uid, isoOf, sortProjects, projDone, crewOf, stOf, epStats, epName, epTape, tieList, workload, st3Label, orderOf, oget, virtualTasks, jobTasks, ALLT, findTask, orderPeople, orderProgress, setting, tpl, holidayList, holSet, isoAdd, isWork, nextWork, prevWork, addWork, subWork, wdBetween, planFrom, tapeDue, spotTarget, teaserTarget, teaserEarliest, earliestCut, consOf, cutStartOf, internalDateOf, perDateOf, reviewWarn, tapeDateOf, planBack, planToEditor, planWarn, planRows, partAs, edNew, fullEnd, cpDateE, perDateE, edBar, editorBars, scheduledProjects, tapeRisk, riskText, jobDue, edLoads, edConflicts, cascadeData, put, save, patchDoc, remove, syncCrew, ensureOrder, syncOrderFromCrew, syncProjectFromEditor, lightSync, saveProject, deleteProject, saveOrder, setOrderItem, saveTask, saveJob, setStep, scheduleEditor, clearQueue, shiftQueue, shiftPart, shiftJob, moveEvent, startQueue, problems, schema, change };
}

/* ---------- styles: taken from the original board ---------- */
const CSS = `:host{display:block;overflow:auto}
/* Layout idea: a slate-and-gaffer-tape control room. Top bar + tabs; Overview → Board (kanban) → Projects → Team. */
:host{
  --bg:#F3F4F6; --surface:#FFFFFF; --sunken:#ECEEF2; --ink:#151821; --muted:#5D6472; --line:#DFE2E8;
  --tape:#F2C230; --tape-ink:#3A2E00;
  --danger:#D92D20; --danger-bg:#FDECEA; --warn:#C25E00; --warn-bg:#FFF1E0; --ok:#067647; --ok-bg:#E3F6EC;
  --t-producer:#3451C7; --t-creative:#7C3AED; --t-content:#DB2777; --t-graphic:#0E8F9B; --t-editor:#E2580B; --t-coord:#4D7C0F;
  --c-reserve:#7C3AED; --c-shoot:#1E3A8A; --c-shoot-ink:#FFFFFF; --c-air:#15803D; --c-air-ink:#FFFFFF; --c-yindee:#EA580C; --c-yindee-ink:#FFFFFF; --c-other:#7DD3FC; --c-other-ink:#0C3A57;
  --display:"IBM Plex Sans Thai",system-ui,-apple-system,"Segoe UI",Tahoma,sans-serif;
  --body:"IBM Plex Sans Thai",system-ui,-apple-system,"Segoe UI",Tahoma,sans-serif;
  --mono:"IBM Plex Mono",ui-monospace,Menlo,Consolas,monospace;
  --shadow:0 1px 2px rgba(16,20,30,.06),0 2px 8px rgba(16,20,30,.05);
  color-scheme:light;
}
:host([data-mode="dark"]){
  --bg:#101216; --surface:#181B21; --sunken:#1F232A; --ink:#ECEEF2; --muted:#9AA1AE; --line:#2B3038;
  --tape:#F2C230; --tape-ink:#2A2100;
  --danger:#FF6B5E; --danger-bg:#3A1A17; --warn:#FFA347; --warn-bg:#3A2610; --ok:#4ADE95; --ok-bg:#12301F;
  --t-producer:#8EA2FF; --t-creative:#A78BFA; --t-content:#F472B6; --t-graphic:#2CC6D1; --t-editor:#FB8A45; --t-coord:#9BCB4F;
  --c-reserve:#8B5CF6; --c-shoot:#3B5FD9; --c-shoot-ink:#FFFFFF; --c-air:#22A55A; --c-air-ink:#FFFFFF; --c-yindee:#F27A2E; --c-yindee-ink:#1A0D00; --c-other:#7DD3FC; --c-other-ink:#0C3A57;
  --shadow:0 1px 2px rgba(0,0,0,.4); color-scheme:dark;}

*{box-sizing:border-box}
*{scrollbar-width:thin}
.app{min-height:100%;background:var(--bg);color:var(--ink);font-family:var(--body);font-size:14px;line-height:1.55;-webkit-font-smoothing:antialiased}
button,input,select,textarea{font:inherit;color:inherit}
h1,h2,h3{font-family:var(--display);text-wrap:balance;margin:0;line-height:1.25}
.num{font-family:var(--mono);font-variant-numeric:tabular-nums}
a{color:inherit}
:focus-visible{outline:2px solid var(--tape);outline-offset:2px;border-radius:6px}

/* top bar */
.top{position:sticky;top:0;z-index:20;background:var(--surface);border-bottom:1px solid var(--line)}
.top-in{max-width:1400px;margin:0 auto;padding:10px 20px 0;display:flex;flex-direction:column;gap:8px}
.brand-row{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
.brand{display:flex;align-items:center;gap:10px;margin-right:auto}
.slate{width:28px;height:22px;border-radius:4px;background:var(--ink);position:relative;overflow:hidden;flex:none}
.slate::before{content:"";position:absolute;inset:0 0 auto 0;height:7px;background:repeating-linear-gradient(-45deg,var(--tape) 0 5px,var(--ink) 5px 10px)}
.brand h1{font-size:17px;font-weight:700}
.brand small{display:block;color:var(--muted);font-size:12px;font-weight:400}
.sync{font-size:12px;color:var(--muted);display:flex;align-items:center;gap:6px}
.dot{width:8px;height:8px;border-radius:50%;background:var(--muted);display:inline-block}
.sync.live .dot{background:var(--ok)} .sync.warn .dot{background:var(--warn)}
.tabs{display:flex;gap:4px;overflow-x:auto;scrollbar-width:none}
.tab{border:0;background:none;padding:8px 14px 10px;cursor:pointer;color:var(--muted);font-weight:500;border-bottom:3px solid transparent;white-space:nowrap}
.tab:hover{color:var(--ink)}
.tab[draggable="true"]{cursor:grab}
.tab.dragging{opacity:.4}
.tab.drop-before{box-shadow:inset 3px 0 0 var(--tape)}
.tab.drop-after{box-shadow:inset -3px 0 0 var(--tape)}
.tab-sort{border:0;background:none;color:var(--muted);cursor:pointer;padding:8px 10px 10px;font-size:13px;white-space:nowrap;margin-left:auto}
.tab-sort:hover{color:var(--ink)}
.ord{display:flex;flex-direction:column;gap:6px}
.ord-row{display:flex;align-items:center;gap:8px;border:1px solid var(--line);border-radius:8px;padding:8px 10px}
.ord-row .n{font-family:var(--mono);color:var(--muted);width:18px}
.ord-row b{margin-right:auto;font-weight:600}
.tab[aria-current="page"]{color:var(--ink);border-bottom-color:var(--tape);font-weight:600}

main{max-width:1400px;margin:0 auto;padding:20px;display:flex;flex-direction:column;gap:18px}
#view{display:flex;flex-direction:column;gap:14px;min-width:0}
.notice{background:var(--warn-bg);color:var(--warn);border-radius:10px;padding:10px 14px;font-size:13px}
.notice[hidden]{display:none}

/* buttons */
.btn{border:1px solid var(--line);background:var(--surface);padding:7px 14px;border-radius:8px;cursor:pointer;font-weight:500;display:inline-flex;align-items:center;gap:6px}
.btn:hover{background:var(--sunken)}
.btn:disabled{opacity:.35;cursor:default;background:var(--surface)}
.btn.primary{background:var(--ink);color:var(--bg);border-color:var(--ink)}
.btn.primary:hover{opacity:.9}
.btn.danger{color:var(--danger);border-color:transparent;background:none}
.btn.danger:hover{background:var(--danger-bg)}
.btn.sm{padding:4px 10px;font-size:13px}
.ro .needs-write{display:none!important}

/* section header */
.sec-h{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.sec-h h2{font-size:18px;font-weight:700;margin-right:auto}
.sec-h p{margin:0;color:var(--muted);font-size:13px;width:100%}

/* KPI strip */
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px}
.kpi{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.kpi b{display:block;font-family:var(--mono);font-size:28px;font-weight:600;line-height:1.1}
.kpi span{color:var(--muted);font-size:13px}
.kbtn{cursor:pointer;text-align:left;font:inherit;color:inherit}
.kbtn:hover{border-color:var(--muted)}
.kbtn[aria-pressed="true"]{border-color:var(--ink);box-shadow:inset 0 0 0 1px var(--ink)}
.kpi.bad b{color:var(--danger)} .kpi.soon b{color:var(--warn)} .kpi.good b{color:var(--ok)}

/* team cards */
.teams{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:12px}
.tcard{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px;display:flex;flex-direction:column;gap:10px;border-top:4px solid var(--tc)}
.tcard h3{font-size:15px;display:flex;align-items:center;gap:8px}
.tcard .meta{display:flex;gap:14px;font-size:13px;color:var(--muted);flex-wrap:wrap}
.tcard .meta b{color:var(--ink);font-family:var(--mono)}
.tcard .meta .bad b{color:var(--danger)}
.stack{display:flex;height:10px;border-radius:5px;overflow:hidden;background:var(--sunken)}
.stack i{display:block;height:100%}
.legend{display:flex;flex-wrap:wrap;gap:6px 12px;font-size:12px;color:var(--muted)}
.legend span{display:inline-flex;align-items:center;gap:5px}
.legend i{width:9px;height:9px;border-radius:2px;display:inline-block}
.tcard .btn{align-self:flex-start}

.two{display:grid;grid-template-columns:1.4fr 1fr;gap:12px}
@media (max-width:900px){.two{grid-template-columns:1fr}}
.panel{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px;display:flex;flex-direction:column;gap:10px;min-width:0}
.panel h3{font-size:15px}
.rows{display:flex;flex-direction:column}
.row{display:grid;grid-template-columns:auto 1fr auto;gap:10px;align-items:center;padding:9px 4px;border-top:1px solid var(--line);cursor:pointer;border-radius:6px}
.row:first-child{border-top:0}
.row:hover{background:var(--sunken)}
.row .t{min-width:0}
.row .t div{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.row .t small{color:var(--muted);font-size:12px}
.empty{color:var(--muted);font-size:13px;padding:10px 0}

/* chips & pills */
.chip{display:inline-flex;align-items:center;gap:6px;padding:2px 9px;border-radius:999px;font-size:12px;font-weight:600;background:color-mix(in srgb,var(--c) 14%,transparent);color:var(--c);white-space:nowrap}
.chip::before{content:"";width:6px;height:6px;border-radius:50%;background:var(--c)}
.pill{display:inline-block;padding:1px 8px;border-radius:6px;font-size:12px;font-weight:600;white-space:nowrap}
.pill.overdue{background:var(--danger);color:#fff}
.pill.soon{background:var(--warn-bg);color:var(--warn)}
.pill.ok{background:var(--sunken);color:var(--muted)}
.pill.done{background:var(--ok-bg);color:var(--ok)}
.prio{font-size:11px;font-weight:700;letter-spacing:.02em;padding:1px 6px;border-radius:4px}
.prio.p1{background:var(--danger-bg);color:var(--danger)}
.prio.p2{background:var(--warn-bg);color:var(--warn)}
.prio.p3,.prio.p4{background:var(--sunken);color:var(--muted)}

/* filters */
.filters{display:flex;gap:8px;flex-wrap:wrap;align-items:center;background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:10px 12px}
.fchip{border:1px solid var(--line);background:var(--surface);border-radius:999px;padding:4px 12px;cursor:pointer;font-size:13px;font-weight:500;display:inline-flex;align-items:center;gap:6px}
.fchip i{width:8px;height:8px;border-radius:50%;background:var(--c,var(--muted))}
.fchip[aria-pressed="true"]{background:var(--ink);color:var(--bg);border-color:var(--ink)}
.filters select,.filters input{border:1px solid var(--line);background:var(--surface);border-radius:8px;padding:5px 10px;font-size:13px;max-width:200px}
.filters .grow{flex:1;min-width:140px;max-width:none}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;margin-left:auto}
.seg button{border:0;background:var(--surface);padding:5px 12px;cursor:pointer;font-size:13px}
.seg button[aria-pressed="true"]{background:var(--ink);color:var(--bg)}

/* kanban */
.board{display:grid;grid-auto-flow:column;grid-auto-columns:minmax(250px,1fr);gap:10px;overflow-x:auto;padding-bottom:8px;align-items:start}
.col{background:var(--sunken);border-radius:12px;padding:8px;display:flex;flex-direction:column;gap:8px;min-height:120px}
.col.over{outline:2px dashed var(--tape);outline-offset:-2px}
.col-h{display:flex;align-items:center;gap:8px;padding:4px 6px;font-weight:600;font-size:13px}
.col-h i{width:9px;height:9px;border-radius:50%}
.col-h .n{margin-left:auto;color:var(--muted);font-family:var(--mono);font-size:12px}
.card{background:var(--surface);border:1px solid var(--line);border-left:4px solid var(--tc);border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:7px;cursor:pointer;box-shadow:var(--shadow);text-align:left;width:100%}
.card:hover{border-color:color-mix(in srgb,var(--tc) 50%,var(--line))}
.card.dragging{opacity:.5}
.card .title{font-weight:600;line-height:1.4}
.card .sub{font-size:12px;color:var(--muted);display:flex;gap:6px;flex-wrap:wrap;align-items:center}
.card .foot{display:flex;align-items:center;gap:6px;flex-wrap:wrap;font-size:12px}
.card .who{margin-left:auto;color:var(--muted);font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:110px}
.bar{height:4px;background:var(--sunken);border-radius:2px;overflow:hidden}
.bar i{display:block;height:100%;background:var(--tc)}

/* table */
.tablewrap{overflow-x:auto;background:var(--surface);border:1px solid var(--line);border-radius:12px}
table{border-collapse:collapse;width:100%;min-width:900px;font-size:13px}
th,td{text-align:left;padding:9px 12px;border-bottom:1px solid var(--line);vertical-align:middle}
th{font-weight:600;color:var(--muted);font-size:12px;background:var(--sunken);cursor:pointer;user-select:none;white-space:nowrap}
tbody tr{cursor:pointer}
tbody tr:hover{background:var(--sunken)}
td.title{font-weight:600}

/* projects */
.pgrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:12px}
.pdrag-before{box-shadow:inset 0 3px 0 var(--tape)!important}
.pdrag-after{box-shadow:inset 0 -3px 0 var(--tape)!important}
.pcard.pdrag-before{box-shadow:inset 3px 0 0 var(--tape)!important}
.pcard.pdrag-after{box-shadow:inset -3px 0 0 var(--tape)!important}
[data-pid][draggable="true"]{cursor:grab}
[data-pid].dragging{opacity:.45}
.pcard{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px;display:flex;flex-direction:column;gap:10px}
.pcard .hd{display:flex;gap:8px;align-items:flex-start}
.pcard .hd h3{font-size:15px;margin-right:auto}
.pcard .code{font-family:var(--mono);font-size:12px;color:var(--muted)}
.dates{display:grid;grid-template-columns:repeat(auto-fit,minmax(72px,1fr));gap:8px;font-size:12px}
.dates div{background:var(--sunken);border-radius:8px;padding:6px 8px}
.dates span{display:block;color:var(--muted)}
.dates b{font-family:var(--mono);font-weight:600}
.prog{display:flex;align-items:center;gap:10px;font-size:12px;color:var(--muted)}
.prog .bar{flex:1;height:6px}
.prog .bar i{background:var(--ok)}
.pteams{display:flex;gap:6px;flex-wrap:wrap}
.pstat{font-size:12px;font-weight:600;padding:2px 8px;border-radius:6px;background:var(--sunken);color:var(--muted);white-space:nowrap}
.pstat.live{background:var(--tape);color:var(--tape-ink)}

/* crew matrix */
.matrix td,.matrix th{vertical-align:top}
.matrix th.tm{border-top:3px solid var(--tc)}
.matrix td.pn{min-width:220px}
.matrix tr.pgrp td{background:var(--surface-2,rgba(127,127,127,.08));padding:6px 10px;position:sticky;left:0}.pgrp-b{background:none;border:0;color:var(--ink);font:inherit;font-weight:700;font-size:14px;cursor:pointer;padding:2px 0}.pgrp-b .num{color:var(--muted);font-weight:500}.pgrp-h{margin:14px 0 8px}
.matrix td.pn b{display:block}
.matrix td.pn small{color:var(--muted);font-size:12px}
.names{display:flex;flex-wrap:wrap;gap:4px}
.nm{display:inline-flex;align-items:center;gap:5px;padding:2px 8px 2px 3px;border-radius:999px;background:var(--sunken);font-size:12px;white-space:nowrap}
.nm .av{width:20px;height:20px;font-size:11px}
.nm.ghost{background:none;border:1px dashed var(--line);color:var(--muted)}
.nm em{font-style:normal;color:var(--muted);font-family:var(--mono);font-size:11px}
.none{color:var(--muted);font-size:12px}
.crew{display:grid;grid-template-columns:auto 1fr;gap:6px 10px;align-items:start;font-size:12px}
.crew>span:nth-child(odd){color:var(--tc);font-weight:600;padding-top:2px;white-space:nowrap}
.pick{display:flex;flex-direction:column;gap:6px;border:1px solid var(--line);border-left:4px solid var(--tc);border-radius:8px;padding:8px 10px}
.pick b{font-size:12px;color:var(--tc)}
.pick .opts{display:flex;flex-wrap:wrap;gap:6px 14px}
.pick label{font-size:13px;display:inline-flex;gap:6px;align-items:center;font-weight:400;color:var(--ink)}
/* episodes */
.ep-bar{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.ep-bar select{border:1px solid var(--line);background:var(--surface);border-radius:8px;padding:7px 10px;font-weight:600;max-width:100%}
.rolesum{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px}
.rs{background:var(--surface);border:1px solid var(--line);border-top:4px solid var(--tc);border-radius:12px;padding:10px 14px;display:flex;flex-direction:column;gap:6px}
.rs h3{font-size:14px;display:flex;align-items:baseline;gap:8px}
.rs h3 .num{margin-left:auto;font-size:18px}
.rs .bar{height:6px}
.rs small{color:var(--muted);font-size:12px}
.rs small b{color:var(--warn);font-weight:600}
.mxwrap{overflow:auto;background:var(--surface);border:1px solid var(--line);border-radius:12px;max-height:calc(100vh - 260px);min-height:220px}
table.mx{border-collapse:separate;border-spacing:0;min-width:0;width:max-content;font-size:12px}
.mx th,.mx td{padding:0;border-bottom:1px solid var(--line);text-align:center;vertical-align:middle;background:var(--surface)}
.mx thead th{position:sticky;z-index:2;background:var(--sunken);cursor:default}
.mx thead tr:first-child th{top:0;height:30px}
.mx thead tr:nth-child(2) th{top:30px}
.mx th.grp{color:var(--tc);font-size:12px;font-weight:700;border-top:3px solid var(--tc);border-left:2px solid var(--line);padding:0 8px;white-space:nowrap;text-align:left}
.mx th.stp{width:66px;min-width:66px;max-width:66px;height:52px;padding:4px 3px;font-weight:600;font-size:11px;line-height:1.25;white-space:normal;color:var(--muted)}
.mx .gs{border-left:2px solid var(--line)}
.mx .sticky{position:sticky;left:0;z-index:1;text-align:left;border-right:1px solid var(--line);min-width:230px;max-width:260px}
.mx thead .sticky{z-index:3}
.mx td.sticky{padding:6px 10px}
.mx td.c{height:44px}
.mx td.tot{padding:0 12px;min-width:120px;border-left:2px solid var(--line)}
.mx tfoot td{position:sticky;bottom:0;background:var(--sunken);font-family:var(--mono);font-size:11px;height:30px;color:var(--muted);z-index:1}
.mx tfoot td.sticky{z-index:2;font-family:var(--body);font-weight:600;color:var(--ink)}
.mx tfoot td.hot{color:var(--warn);font-weight:700}
.eplink{border:0;background:none;padding:0;text-align:left;cursor:pointer;display:flex;flex-direction:column;gap:2px;width:100%}
.eplink b{font-size:13px;line-height:1.3}
.eplink .no{font-family:var(--mono);font-size:11px;color:var(--muted)}
.eplink small{display:flex;gap:6px;align-items:center;flex-wrap:wrap;color:var(--muted);font-size:11px}
.eplink:hover b{text-decoration:underline}
.st{width:28px;height:28px;border-radius:7px;display:inline-grid;place-items:center;font-size:14px;font-weight:700;line-height:1;border:2px solid var(--line);background:var(--surface);color:transparent;padding:0;cursor:pointer;flex:none}
button.st:hover{border-color:var(--ink)}
.st-doing{border-color:#F2A60C;background:linear-gradient(135deg,#F2A60C 50%,transparent 50%)}
.st-done{border-color:var(--ok);background:var(--ok);color:#fff}
.st-na{border-style:dashed;color:var(--muted);background:var(--sunken)}
.tot .bar{height:6px}
.tot .bar i{background:var(--ok)}
.tot span{font-family:var(--mono);font-size:12px;font-weight:600}
.pop{position:fixed;z-index:60;background:var(--surface);border:1px solid var(--line);border-radius:12px;box-shadow:0 12px 32px rgba(0,0,0,.18);padding:6px;display:flex;flex-direction:column;min-width:200px}
.pop[hidden]{display:none}
.pop-h{font-size:12px;color:var(--muted);padding:6px 8px 8px;border-bottom:1px solid var(--line);margin-bottom:4px;max-width:240px}
.pop-h b{display:block;color:var(--ink);font-size:13px}
.pop button{border:0;background:none;display:flex;align-items:center;gap:10px;padding:6px 8px;border-radius:8px;cursor:pointer;text-align:left;font-size:13px}
.pop button:hover,.pop button[aria-pressed="true"]{background:var(--sunken)}
.pop button[aria-pressed="true"]{font-weight:700}
.pop button .st{width:22px;height:22px;font-size:12px;pointer-events:none}
.pop small{color:var(--muted);font-size:11px;padding:6px 8px 2px}
.stlegend{display:flex;gap:14px;flex-wrap:wrap;font-size:12px;color:var(--muted);align-items:center}
.stlegend span{display:inline-flex;gap:6px;align-items:center}
.stlegend .st{width:18px;height:18px;font-size:10px;cursor:default}
.ck{display:flex;flex-direction:column;gap:2px;border:1px solid var(--line);border-left:4px solid var(--tc);border-radius:8px;padding:8px 10px;margin-top:6px}
.ck b{font-size:12px;color:var(--tc);margin-bottom:2px}
.ck-row{display:grid;grid-template-columns:1fr auto;gap:8px;align-items:center;padding:3px 0;border-top:1px dashed var(--line)}
.ck-row:first-of-type{border-top:0}
.ck-row span{font-size:13px}
.ck-row select{border:1px solid var(--line);background:var(--surface);border-radius:6px;padding:3px 6px;font-size:12px}
/* tape type */
.tape-b{display:inline-block;font-size:11px;font-weight:700;padding:1px 7px;border-radius:5px;white-space:nowrap;border:1px solid var(--line);color:var(--muted);background:var(--surface)}
.tie-b{display:inline-block;font-size:11px;font-weight:700;padding:1px 7px;border-radius:5px;white-space:nowrap;background:var(--danger-bg);color:var(--danger);border:1px solid color-mix(in srgb,var(--danger) 35%,transparent);margin-left:4px}
.tape-b.client{background:var(--ink);color:var(--tape);border-color:var(--ink)}
:host([data-mode="dark"]) .tape-b.client{background:#3A2E00;color:var(--tape);border-color:#5A4800}
/* calendar */
.cal-bar{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.cal-bar h3{font-size:20px;min-width:170px}
.cal-bar select{border:1px solid var(--line);background:var(--surface);border-radius:8px;padding:6px 10px;font-size:13px;max-width:240px}
.cal{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:1px;background:var(--line);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.cal .dh{background:var(--sunken);padding:7px 8px;font-size:12px;font-weight:600;color:var(--muted)}
.day{background:var(--surface);min-height:112px;padding:6px;display:flex;flex-direction:column;gap:4px;cursor:pointer;min-width:0;position:relative}
.day:hover{background:color-mix(in srgb,var(--sunken) 60%,var(--surface))}
.day.we{background:color-mix(in srgb,var(--sunken) 40%,var(--surface))}
.day.out{background:var(--bg)}
.day.out .dn{opacity:.4}
.day.over{outline:2px dashed var(--tape);outline-offset:-3px}
.dn{font-family:var(--mono);font-size:12px;font-weight:600;align-self:flex-start;padding:0 6px;border-radius:999px;line-height:20px}
.day.today .dn{background:var(--tape);color:var(--tape-ink)}
.day .add{position:absolute;top:5px;right:6px;font-size:14px;color:var(--muted);opacity:0}
.day:hover .add{opacity:1}
.ro .day .add{display:none}
.ev{display:block;width:100%;text-align:left;border:0;border-radius:6px;padding:3px 6px;font-size:11.5px;line-height:1.35;cursor:pointer;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:500}
.ev b{font-weight:700}
.ev.shoot{background:var(--c-shoot);color:var(--c-shoot-ink)}
.ev.air{background:var(--c-air);color:var(--c-air-ink)}
.ev.per{background:none;border:1px dashed var(--c-reserve);color:var(--ink)}
.ev.spotd{background:#7C3AED;color:#fff}
.ev.tape{background:var(--ink);color:var(--bg)}
.ev.reserve{background:var(--c-reserve);color:#fff}
.ev.yindee{background:var(--c-yindee);color:var(--c-yindee-ink)}
.ev.other{background:var(--c-other);color:var(--c-other-ink)}
.ev.research{background:#0E7490;color:#fff}
.ev.shootx{background:var(--c-shoot);color:var(--c-shoot-ink)}
.ev.meeting{background:#DB2777;color:#fff}
.qseg{display:inline-flex;flex-wrap:wrap;max-width:100%;border:1px solid var(--line);border-radius:10px;overflow:hidden}
.qseg button{border:0;background:var(--surface);padding:8px 14px;cursor:pointer;font-weight:600;font-size:13px}
.qseg button[aria-pressed="true"]{background:var(--ink);color:var(--bg)}
.qgrp{display:grid;grid-template-columns:1fr 1fr;gap:12px}
.qgrp[hidden]{display:none}
@media (max-width:520px){.qgrp{grid-template-columns:1fr}}
.ev.due{background:none;border:1px dashed var(--muted);color:var(--ink)}
.ev.cl{box-shadow:inset 3px 0 0 var(--danger)}
.ev.dragging{opacity:.5}
.calkey{display:flex;gap:14px;flex-wrap:wrap;font-size:12px;color:var(--muted);align-items:center}
.calkey span{display:inline-flex;align-items:center;gap:6px}
.calkey i{width:14px;height:10px;border-radius:3px;display:inline-block}
.agenda{display:flex;flex-direction:column}
.ag{display:grid;grid-template-columns:62px 1fr;gap:12px;padding:10px 0;border-top:1px solid var(--line)}
.ag:first-child{border-top:0}
.ag .d{text-align:center;line-height:1.15}
.ag .d b{display:block;font-family:var(--mono);font-size:20px}
.ag .d small{color:var(--muted);font-size:11px}
.ag .d.today b{color:var(--warn)}
.ag .evs{display:flex;flex-direction:column;gap:5px;min-width:0}
.ag .ev{font-size:13px;padding:5px 9px;white-space:normal}
@media (max-width:700px){.day{min-height:70px;padding:3px}.ev{font-size:10px;padding:2px 4px}.cal .dh{padding:5px 4px;font-size:11px}.day .add{display:none}}
/* project sections in tasks */
.psec{background:var(--surface);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.psec-h{display:flex;gap:12px 20px;align-items:center;flex-wrap:wrap;padding:12px 16px;background:var(--sunken);border-bottom:1px solid var(--line)}
.psec-t{min-width:200px;flex:1}
.psec-t h3{font-size:15px}
.psec-t>small{color:var(--muted);font-size:12px}
.psec-tags{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin-top:4px}
.psec-tags small{color:var(--muted);font-size:12px}
.psec-tags .tie-b{margin-left:0}
.psec-d{display:flex;gap:6px 16px;flex-wrap:wrap;font-size:12px;color:var(--muted)}
.psec-d b{color:var(--ink);font-weight:600}
.psec-a{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.psec-c{display:flex;gap:4px 16px;flex-wrap:wrap;font-size:12px;padding:8px 16px;border-bottom:1px solid var(--line);color:var(--ink)}
.psec-b{padding:4px 12px}
.psec-b .empty{padding:10px 4px}
.tl{display:grid;grid-template-columns:auto 1fr auto auto auto;gap:10px;align-items:center;padding:9px 4px;border-top:1px solid var(--line);cursor:pointer;border-radius:6px}
.tl:first-child{border-top:0}
.tl:hover{background:var(--sunken)}
.tl .t{min-width:0}
.tl .t b{display:block;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.tl .t small{color:var(--muted);font-size:12px}
@media (max-width:640px){.tl{grid-template-columns:1fr auto}.tl>.chip:first-child,.tl .prio{display:none}.tl>.chip:nth-of-type(2){display:none}}
/* work order */
.order-form .m-b{gap:14px}
.osec{border:1px solid var(--line);border-left:4px solid var(--tc);border-radius:10px;padding:12px 14px;display:flex;flex-direction:column;gap:10px;scroll-margin-top:10px}
.otpl{border:1px dashed var(--line);border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:8px}.otpl-h{display:flex;gap:8px;align-items:center;flex-wrap:wrap}.otpl .pill{font-size:11px;padding:2px 8px;border-radius:99px;background:var(--sunken);color:var(--muted)}.otpl .pill.on{background:#FDE047;color:#1f1f1f}
.otpl-g{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:8px}.otpl-g label{display:flex;flex-direction:column;gap:3px;font-size:12px}.otpl-g input{width:100%}.otpl-g small{color:var(--muted);font-size:10px}.otpl-g label.diff input{border-color:#F59E0B;background:color-mix(in srgb,#F59E0B 12%,transparent);font-weight:700}
.ohead{padding:10px 12px;border-radius:10px;background:var(--sunken);line-height:1.6}
.rodate{padding:9px 12px;border:1px dashed var(--line);border-radius:8px;background:var(--sunken);font-weight:600}.owho{font-size:13px;text-align:right}.owho b{margin-left:4px}
.osec-h{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.osec-h h3{font-size:15px;color:var(--tc);margin-right:auto}
.osec-h select{border:1px solid var(--line);background:var(--surface);border-radius:8px;padding:6px 10px;min-width:200px}
.oit{border-top:1px dashed var(--line);padding-top:10px;display:flex;flex-direction:column;gap:8px}
.oit:first-of-type{border-top:0;padding-top:0}
.oit-h{display:flex;align-items:center;gap:8px 12px;flex-wrap:wrap}
.oit-h b{font-size:13px;margin-right:auto}
.oit-f{display:grid;grid-template-columns:1fr 1fr;gap:8px 12px}
.oit-f[hidden],.field[hidden],.oit[hidden]{display:none}
@media (max-width:520px){.oit-f{grid-template-columns:1fr}}
.st3{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;flex-wrap:wrap}
.st3 label{position:relative;cursor:pointer}
.st3 input{position:absolute;opacity:0;inset:0;cursor:pointer}
.st3 span{display:block;padding:4px 10px;font-size:12px;font-weight:600;color:var(--muted)}
.st3 label+label span{border-left:1px solid var(--line)}
.st3 input:focus-visible+span{outline:2px solid var(--tape);outline-offset:-2px}
.st3-na input:checked+span{background:var(--sunken);color:var(--muted);text-decoration:line-through}
.st3-todo input:checked+span{background:var(--sunken);color:var(--ink)}
.st3-doing input:checked+span{background:#FDB022;color:#3A2600}
.st3-done input:checked+span{background:var(--ok);color:#fff}
.st3 input:disabled+span{cursor:default}
.thumbs{display:flex;gap:8px;flex-wrap:wrap}
.thumbs img{width:84px;height:84px;object-fit:cover;border-radius:8px;border:1px solid var(--line);display:block}
.thumbs .th{position:relative}
.thumbs .th .x{position:absolute;top:2px;right:2px;background:var(--surface);border-radius:50%;width:22px;height:22px;padding:0;font-size:16px;box-shadow:var(--shadow)}
.brief{background:var(--warn-bg);border-radius:8px;padding:8px 10px;font-size:12px;display:flex;flex-direction:column;gap:6px}
.brief b{color:var(--warn)}
.brief p{margin:0;color:var(--ink)}
.brief .thumbs img{width:56px;height:56px}
.obrief:empty{display:none}
.psec-o{padding:12px}
.ogrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:10px}
.ocol{border:1px solid var(--line);border-top:3px solid var(--tc);border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:6px;cursor:pointer}
.ocol:hover{border-color:var(--muted);border-top-color:var(--tc)}
.ocol-h b{color:var(--tc);font-size:13px;display:block}
.ocol-h small{color:var(--muted);font-size:12px}
.oli{display:flex;align-items:center;gap:7px;font-size:12px;line-height:1.35}
.oli span:nth-child(2){flex:1;min-width:0}
.oli small{color:var(--muted);font-size:11px;white-space:nowrap}
.odot{width:10px;height:10px;border-radius:50%;flex:none;border:2px solid var(--line);background:var(--surface)}
.odot.doing{background:#FDB022;border-color:#FDB022}
.odot.done{background:var(--ok);border-color:var(--ok)}
.odot.na{border-style:dashed}
.ogrid-empty{display:flex;align-items:center;gap:12px;padding:6px 4px}
.sub-h{margin:6px 4px 2px;font-size:12px;font-weight:600;color:var(--muted)}
/* summary table */
table.sum{min-width:760px}
.sum th{text-align:center;cursor:default;font-size:12px}
.sum th.st-h{color:var(--tc);border-top:3px solid var(--tc)}
.sum th.sp,.sum td.sp{text-align:left;min-width:220px}
.sum tbody tr{cursor:default}
.sum tbody tr:hover{background:none}
.sum td{vertical-align:middle;padding:10px}
.sp-name{border:0;background:none;padding:0;font-weight:700;font-size:14px;text-align:left;cursor:pointer;color:var(--ink)}
.sp-name:hover{text-decoration:underline}
.sp-tags{display:flex;gap:4px;flex-wrap:wrap;margin-top:4px}
.sp-tags .tie-b{margin-left:0}
td.sa{white-space:nowrap;text-align:center}
td.sa small{display:block;font-size:11px;color:var(--muted)}
td.sa small.bad{color:var(--danger);font-weight:700}
td.sa small.warn{color:var(--warn);font-weight:700}
td.sc{text-align:center}
.scell{display:inline-flex;align-items:center;gap:6px;border:1px solid var(--line);border-radius:999px;padding:5px 12px;cursor:pointer;font-size:13px;background:var(--surface);color:var(--ink);white-space:nowrap}
.scell:hover{border-color:var(--muted)}
.scell small{color:inherit;opacity:.8;font-size:11px}
.sdot,.sdot-l{width:11px;height:11px;border-radius:50%;display:inline-block;background:var(--line)}
.scell.done{background:var(--ok-bg);border-color:transparent;color:var(--ok)}.scell.done .sdot,.sdot-l.done{background:var(--ok)}
.scell.doing{background:#FEF3C7;border-color:transparent;color:#92400E}.scell.doing .sdot,.sdot-l.doing{background:#F59E0B}
.scell.late{background:var(--danger-bg);border-color:transparent;color:var(--danger)}.scell.late .sdot,.sdot-l.late{background:var(--danger)}
.scell.todo .sdot,.sdot-l.todo{background:var(--surface);border:2px solid var(--line)}
.scell.none{color:var(--muted)}.scell.none .sdot{display:none}
.sname{font-size:12px;color:var(--muted);margin-top:4px}
:host([data-mode="dark"]) .scell.doing{background:#3A2A0A;color:#FCD34D}
/* editor queue */
.oauto{display:flex;gap:8px;align-items:center;flex-wrap:wrap;background:var(--sunken);border-radius:8px;padding:8px 10px;font-size:12px;color:var(--muted)}
.oauto-r{width:100%}
.oauto-r:empty{display:none}
.ptab{border-collapse:collapse;min-width:0;width:100%;font-size:12px;margin-top:4px}
.ptab td{padding:3px 6px;border-bottom:1px dashed var(--line);background:none}
.ptab td.num{text-align:right;white-space:nowrap}
.gwrap{overflow:auto;background:var(--surface);border:1px solid var(--line);border-radius:12px;max-height:calc(100vh - 240px)}
.ghead,.grow{display:flex;width:max-content;min-width:100%}
.ghead{position:sticky;top:0;z-index:4;background:var(--sunken);border-bottom:1px solid var(--line)}
.gname{position:sticky;left:0;z-index:3;width:160px;flex:none;background:var(--surface);border-right:1px solid var(--line);padding:8px 12px;display:flex;flex-direction:column;justify-content:center}
.gname.gh{background:var(--sunken);z-index:5}
.gname b{font-size:13px}
.gname small{font-size:11px;color:var(--muted)}
.row .t small.bad{color:var(--danger);font-weight:700}.row .t small.warn{color:var(--warn);font-weight:700}
.gname .warn{color:var(--warn);font-weight:700}.gname .bad{color:var(--danger);font-weight:700}
.gmrow,.gdrow{display:flex}
.gm{font-size:12px;font-weight:700;padding:4px 6px;border-left:1px solid var(--line);white-space:nowrap;overflow:hidden}
.gd{width:30px;flex:none;text-align:center;font-size:11px;line-height:1.15;padding:3px 0;border-left:1px solid var(--line)}
.gd small{display:block;color:var(--muted);font-size:9px}
.gd.off{background:color-mix(in srgb,var(--danger) 22%,transparent);color:var(--danger)}.gd.off b{color:var(--danger)}.gd.off small{color:var(--danger)}
.gd.now{background:var(--tape);color:var(--tape-ink)}
.gd.now small{color:var(--tape-ink)}
.grow{border-bottom:1px solid var(--line)}
.glane{position:relative;display:flex;flex:none}
.gc{width:30px;flex:none;border-left:1px solid color-mix(in srgb,var(--line) 60%,transparent)}
.gc.off{background:repeating-linear-gradient(135deg,color-mix(in srgb,var(--danger) 22%,transparent) 0 4px,color-mix(in srgb,var(--danger) 8%,transparent) 4px 8px)}
.gc.l2{background:#FEF3C7}.gc.l3{background:var(--danger-bg)}
.gc.now{box-shadow:inset 2px 0 0 var(--tape)}
.gbar{position:absolute;height:28px;border-radius:7px;background:var(--sunken);border:1px solid color-mix(in srgb,var(--t-editor) 45%,var(--line));overflow:hidden;cursor:grab;touch-action:none;user-select:none;box-shadow:var(--shadow)}
.gbar.job{background:#334155;border-color:#334155}
.gbar.gonl{border:1.5px dashed #1E40AF;opacity:.95}.gbar.gonl.gsub{border-color:#475569}
.ggap{position:absolute;top:7px;height:24px;border:1.5px dashed var(--ok,#16A34A);background:color-mix(in srgb,var(--ok,#16A34A) 10%,transparent);color:var(--ok,#16A34A);border-radius:6px;font:600 11px/1 inherit;font-family:inherit;cursor:pointer;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:0 4px;z-index:0}.ggap:hover{background:color-mix(in srgb,var(--ok,#16A34A) 22%,transparent)}.ggap.open{border-style:dotted;opacity:.8}
.gbar.job.done{opacity:.45}
.gbar.cl{border-left:4px solid var(--danger)}
.gbar.late{outline:2px solid var(--danger);outline-offset:1px}
.gbar.dragging{opacity:.75;cursor:grabbing;z-index:6;box-shadow:0 8px 20px rgba(0,0,0,.25)}
.gbar i{position:absolute;top:0;bottom:0}.gbar .gms{position:absolute;top:0;bottom:0;width:2px;background:#FDE047;z-index:4;text-decoration:none;pointer-events:auto}.gbar .gms em{position:absolute;top:0;right:2px;font:800 9px/1 inherit;font-family:inherit;font-style:normal;background:#FDE047;color:#1f1f1f;padding:1px 2px;border-radius:0 0 3px 3px;white-space:nowrap}.gbar .ghole{position:absolute;top:-2px;bottom:-2px;z-index:2;background:repeating-linear-gradient(135deg,color-mix(in srgb,var(--danger) 22%,var(--surface)) 0 4px,color-mix(in srgb,var(--danger) 8%,var(--surface)) 4px 8px);border-left:1px dashed color-mix(in srgb,var(--danger) 50%,transparent);border-right:1px dashed color-mix(in srgb,var(--danger) 50%,transparent);pointer-events:none}.gbar i.gin{z-index:1;box-shadow:inset 0 0 0 2px rgba(255,255,255,.7)}
.gbar .ph-cut{background:var(--t-editor)}
.gbar .ph-cm{background:color-mix(in srgb,var(--t-editor) 60%,var(--surface))}
.gbar .ph-cm2{background:color-mix(in srgb,var(--t-editor) 42%,var(--surface))}
.gbar .ph-cl{background:var(--danger)}
.gbar .ph-sub{background:#64748B}
.gbar .ph-del{background:#0E8F9B}
.gbar .ph-spot{background:#7C3AED}
.gbar .ph-onl{background:#2563EB}
.gdue{position:absolute;width:0;height:0;border-left:6px solid transparent;border-right:6px solid transparent;border-top:9px solid var(--ink);z-index:2;pointer-events:none}
.gbar .gl{position:relative;z-index:3;display:block;padding:5px 8px;font-size:12px;font-weight:700;color:#fff;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;text-shadow:0 1px 2px rgba(0,0,0,.45);pointer-events:none}
.gair{position:absolute;width:12px;height:12px;background:var(--c-air);transform:rotate(45deg);border:2px solid var(--surface);z-index:2;pointer-events:none}
.bk-st{display:inline-block;padding:2px 9px;border-radius:999px;font-size:12px;font-weight:700;white-space:nowrap}
.bk-st.todo{background:var(--sunken);color:var(--muted)}.bk-st.doing{background:#FEF3C7;color:#92400E}.bk-st.done{background:color-mix(in srgb,var(--ok) 16%,transparent);color:var(--ok)}.bk-st.na{border:1px dashed var(--line);color:var(--muted)}
table.bk td{text-align:left;vertical-align:middle}table.bk td small{display:block;font-size:11px}table.bk th{text-align:left}
table.bk tr.bk-late td{background:color-mix(in srgb,var(--danger) 7%,transparent)}
.bk-where a{font-size:12px;margin-left:6px}
.ti-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(330px,1fr));gap:14px;margin-top:14px}
.ti-card{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px;display:flex;flex-direction:column;gap:10px}
.ti-card.over{border-color:var(--danger)}
.ti-head{display:flex;align-items:flex-start;gap:8px}.ti-head h3{margin:0;font-size:16px;flex:1}.ti-head small{display:block;color:var(--muted);font-weight:400;font-size:12px;margin-top:2px}
.ti-left{text-align:right;line-height:1.1}.ti-left b{font-size:26px;display:block}.ti-left span{font-size:11px;color:var(--muted)}
.ti-left.low b{color:var(--warn,#B7791F)}.ti-left.none b,.ti-left.over b{color:var(--danger)}
.ti-bar{display:flex;height:10px;border-radius:999px;overflow:hidden;background:color-mix(in srgb,var(--line) 70%,transparent)}
.ti-bar i{display:block;height:100%}.ti-bar .aired{background:#151821}.ti-bar .booked{background:#F2C230}
.ti-nums{display:flex;flex-wrap:wrap;gap:4px 14px;font-size:12px;color:var(--muted)}.ti-nums b{color:var(--text,inherit)}
.ti-nums .dot{display:inline-block;width:8px;height:8px;border-radius:50%;margin-right:4px;vertical-align:middle}
.ti-list{margin:0;padding:0;list-style:none;border-top:1px solid var(--line)}
.ti-list li{display:flex;gap:8px;align-items:center;padding:6px 0;border-bottom:1px solid var(--line);font-size:13px}
.ti-list li span.n{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;cursor:pointer}
.ti-list li .num{font-size:12px;color:var(--muted)}.ti-list li.out{opacity:.55}
.ti-air{align-self:center;font-size:12px;color:var(--muted);white-space:nowrap}
.ti-row{display:grid;grid-template-columns:minmax(0,1.4fr) 140px minmax(0,1.6fr) auto;gap:6px;margin-bottom:6px}.ti-row>*{min-width:0}
@media (max-width:640px){.ti-row{grid-template-columns:1fr 1fr}.ti-row [name="ti_l"]{grid-column:1/-1}}
.rs-day{display:grid;grid-template-columns:76px 1fr;gap:14px;padding:12px 0;border-top:1px solid var(--line)}
.rs-day .d{text-align:center;line-height:1.15}.rs-day .d b{display:block;font-family:var(--mono);font-size:22px}.rs-day .d small{color:var(--muted);font-size:11px;display:block;margin-top:4px;line-height:1.4}
.rs-day .d.today b{color:var(--warn)}.rs-day.past{opacity:.6}
.rs-items{display:flex;flex-direction:column;gap:8px;min-width:0}
.rs-it{background:var(--surface);border:1px solid var(--line);border-left:4px solid #0E7490;border-radius:10px;padding:10px 14px;cursor:pointer;text-align:left;font:inherit;color:inherit;width:100%}
.rs-it.shoot{border-left-color:var(--c-shoot)}.rs-it:hover{border-color:var(--ink)}
.rs-it h4{margin:0 0 4px;font-size:15px;display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.rs-meta{display:flex;flex-wrap:wrap;gap:4px 16px;font-size:13px;color:var(--muted)}.rs-meta b{color:var(--ink);font-weight:600}
.rs-note{margin-top:6px;font-size:13px;white-space:pre-wrap;color:var(--ink)}
.rs-rel{font-size:11px;font-weight:700;padding:1px 8px;border-radius:999px;background:color-mix(in srgb,var(--line) 70%,transparent);color:var(--muted)}
.ti-note{font-size:12px;color:var(--muted);white-space:pre-wrap}
.jc-wrap{display:grid;grid-template-columns:minmax(0,1fr) 300px;gap:14px;margin-top:12px;align-items:start}
@media (max-width:900px){.jc-wrap{grid-template-columns:1fr}}
.jc-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:14px;align-content:start}
.jc-card{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:12px 14px;display:flex;flex-direction:column;gap:8px;min-width:0}
.jc-card.over,.jc-free.over{border-color:var(--ink);box-shadow:0 0 0 2px color-mix(in srgb,var(--ink) 18%,transparent)}
.jc-h{display:flex;align-items:center;gap:8px}
.jc-code{font-family:var(--mono);font-weight:700;font-size:16px;background:none;border:0;padding:0;color:var(--ink);cursor:pointer;text-align:left}.jc-code:hover{text-decoration:underline}
.jc-t{font-size:13px;font-weight:600}
.jc-p{background:none;border:0;padding:0;font:inherit;font-weight:600;color:var(--ink);cursor:pointer}.jc-p:hover{text-decoration:underline}
.jc-list{display:flex;flex-direction:column;gap:6px}
.jc-row{display:grid;grid-template-columns:auto auto minmax(0,1fr) auto;gap:8px;align-items:center;text-align:left;font:inherit;font-size:13px;color:inherit;background:var(--surface);border:1px solid var(--line);border-left:4px solid #0E7490;border-radius:8px;padding:6px 10px;cursor:pointer;width:100%}
.jc-row:hover{border-color:var(--ink)}.jc-row.past{opacity:.6}.jc-row[draggable="true"]{cursor:grab}.jc-row.dragging{opacity:.4}
.jc-row.k-shoot,.jc-row.k-shootx{border-left-color:var(--c-shoot)}
.jc-row .n{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.jc-k{font-size:11px;font-weight:700;padding:1px 7px;border-radius:999px;background:color-mix(in srgb,var(--line) 70%,transparent);color:var(--muted);white-space:nowrap}
.jc-free{position:sticky;top:8px;max-height:calc(100vh - 40px);overflow:auto}
.jc-pick{display:flex;flex-direction:column;gap:4px;max-height:220px;overflow:auto;border:1px solid var(--line);border-radius:8px;padding:8px}
.jc-pick label{display:flex;gap:6px;align-items:center;font-size:13px}
.gd.nar,.gc.nar{padding:0;border-left-color:transparent}
.gd.wk,.gc.wk{border-left:1px solid color-mix(in srgb,var(--ink) 28%,transparent)}
.gname{width:170px}.gname b{font-size:14px}
.gbar{height:32px}
.gbar .gl{padding:7px 9px;font-size:12.5px}
.gbar i em{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;font-size:10px;line-height:1;font-weight:700;font-style:normal;letter-spacing:.02em;color:#fff;opacity:.92;text-shadow:0 1px 1px rgba(0,0,0,.35);pointer-events:none;white-space:nowrap;overflow:hidden}
.gbar .ph-cut em{display:none}
.gbar .ghole{background:var(--surface);border:0;top:-1px;bottom:-1px;opacity:.85}
.gc.now{box-shadow:inset 2px 0 0 var(--tape),inset -2px 0 0 var(--tape);background:color-mix(in srgb,var(--tape) 10%,transparent)}
.ggap{top:9px;height:26px;border-width:1px;opacity:.75}.ggap:hover{opacity:1}
.gkey{position:relative}.gkey summary{cursor:pointer;font-size:12px;color:var(--muted);list-style:none;padding:5px 10px;border:1px solid var(--line);border-radius:8px;background:var(--surface)}.gkey summary::-webkit-details-marker{display:none}.gkey summary::after{content:" ▾"}.gkey[open] summary::after{content:" ▴"}
.gkey .calkey{position:absolute;right:0;top:calc(100% + 6px);z-index:8;width:min(560px,80vw);background:var(--surface);border:1px solid var(--line);border-radius:10px;padding:12px;box-shadow:var(--shadow)}
.btn.on{border-color:var(--ink);font-weight:700}
.err{color:var(--danger);font-size:13px}
.sublink{background:var(--sunken);border-radius:8px;padding:6px 10px;font-size:12px;color:var(--muted)}
.sublink b{color:var(--ink)}
.srisk{font-size:11px;font-weight:700;margin-top:3px}.srisk.late{color:var(--danger)}.srisk.tight{color:var(--warn)}
.risk-panel{border-color:color-mix(in srgb,var(--danger) 40%,var(--line))}
.risk-panel h3{color:var(--danger)}
.revh{font-weight:600;font-size:11px;color:var(--c-reserve);background:color-mix(in srgb,var(--c-reserve) 12%,transparent);padding:1px 6px;border-radius:5px;margin-left:4px;white-space:nowrap}
.qtabs{display:flex;gap:4px;align-items:center;border-bottom:1px solid var(--line);margin:-4px 0 4px}
.qtabs button{border:0;background:none;padding:6px 12px 8px;font-weight:600;font-size:14px;color:var(--muted);cursor:pointer;border-bottom:3px solid transparent;margin-bottom:-1px}
.qtabs button[aria-selected="true"]{color:var(--ink);border-bottom-color:var(--tape)}
.qtabs .num{font-size:12px;background:var(--sunken);border-radius:999px;padding:0 7px;margin-left:4px}
/* team */
.tgroups{display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:12px}
.tg{background:var(--surface);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.tg-h{display:flex;align-items:center;gap:8px;padding:12px 16px;border-bottom:1px solid var(--line);border-top:4px solid var(--tc)}
.tg-h h3{font-size:15px;margin-right:auto}
.mem{display:grid;grid-template-columns:36px 1fr auto;gap:10px;align-items:center;padding:10px 16px;border-top:1px solid var(--line);cursor:pointer}
.mem:first-of-type{border-top:0}
.mem:hover{background:var(--sunken)}
.av{width:36px;height:36px;border-radius:50%;display:grid;place-items:center;font-weight:700;color:#fff;background:var(--tc);font-size:14px}
.mem small{display:block;color:var(--muted);font-size:12px}
.load{display:flex;flex-direction:column;align-items:flex-end;gap:3px;font-size:12px}
.load .lv{font-weight:700;padding:1px 8px;border-radius:6px}
.lv.free{background:var(--ok-bg);color:var(--ok)} .lv.norm{background:var(--warn-bg);color:var(--warn)} .lv.heavy{background:var(--danger-bg);color:var(--danger)}

/* modal */
dialog{border:0;border-radius:14px;padding:0;background:var(--surface);color:var(--ink);width:min(640px,calc(100% - 24px));max-height:calc(100% - 24px);box-shadow:0 20px 60px rgba(0,0,0,.3)}
dialog::backdrop{background:rgba(10,12,18,.5)}
.m-h{display:flex;align-items:center;gap:10px;padding:16px 20px;border-bottom:1px solid var(--line)}
.m-h h2{font-size:17px;margin-right:auto}
.m-b{padding:16px 20px;display:grid;grid-template-columns:1fr 1fr;gap:12px}
.m-b .full{grid-column:1/-1}
@media (max-width:520px){.m-b{grid-template-columns:1fr}}
.field{display:flex;flex-direction:column;gap:4px}
.field label{font-size:12px;font-weight:600;color:var(--muted)}
.field input,.field select,.field textarea{border:1px solid var(--line);background:var(--surface);border-radius:8px;padding:8px 10px;width:100%}
.field textarea{min-height:70px;resize:vertical}
.field input[type=range]{padding:0}
.field input[type=checkbox]{width:auto}
.field label.chk{display:inline-flex;flex-direction:row;gap:6px;align-items:center;font-weight:400;font-size:12px;color:var(--muted);margin-top:4px;align-self:flex-start}
.m-f{display:flex;gap:8px;padding:14px 20px;border-top:1px solid var(--line);align-items:center}
.m-f .sp{flex:1}
.err{color:var(--danger);font-size:13px}
.x{border:0;background:none;font-size:22px;line-height:1;cursor:pointer;color:var(--muted);padding:4px 8px;border-radius:6px}
.x:hover{background:var(--sunken)}

.toast{position:fixed;bottom:20px;left:50%;transform:translateX(-50%);background:var(--ink);color:var(--bg);padding:9px 16px;border-radius:10px;font-size:13px;z-index:50;box-shadow:var(--shadow)}
.toast[hidden]{display:none}

@media (max-width:600px){main{padding:14px}.top-in{padding:10px 14px 0}.seg{margin-left:0}}
@media (prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
.tab:disabled{opacity:.45;cursor:not-allowed}
`;

/* ---------- page ---------- */
/** Draws the board into `host`. Styles live in a shadow root, so neither the board's CSS
 * nor Buzz's leaks into the other. Returns the cleanup. */
/* IBM Plex Sans Thai and IBM Plex Mono (Thai and Latin parts), Copyright IBM Corp., SIL Open Font
 * License 1.1 (https://openfontlicense.org). [family, weight, characters, woff2 in base64].
 * Loaded from memory, because Buzz doesn't let a page fetch fonts. If that fails the system font is used. */
const FONTS = [["IBM Plex Mono", "500", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"], ["IBM Plex Mono", "600", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"], ["IBM Plex Sans Thai", "400", "U+02D7, U+0303, U+0331, U+0E01-0E5B, U+200C-200D, U+25CC", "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"], ["IBM Plex Sans Thai", "400", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"], ["IBM Plex Sans Thai", "500", "U+02D7, U+0303, U+0331, U+0E01-0E5B, U+200C-200D, U+25CC", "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"], ["IBM Plex Sans Thai", "500", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"], ["IBM Plex Sans Thai", "600", "U+02D7, U+0303, U+0331, U+0E01-0E5B, U+200C-200D, U+25CC", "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"], ["IBM Plex Sans Thai", "600", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"], ["IBM Plex Sans Thai", "700", "U+02D7, U+0303, U+0331, U+0E01-0E5B, U+200C-200D, U+25CC", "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"], ["IBM Plex Sans Thai", "700", "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD", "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"]];
function loadFonts() {
  const faces = [];
  if (typeof FontFace === "undefined" || !document.fonts) return () => {};
  for (const [family, weight, unicodeRange, data] of FONTS) {
    try {
      const f = new FontFace(family, Uint8Array.from(atob(data), c => c.charCodeAt(0)).buffer, { weight, unicodeRange });
      document.fonts.add(f); faces.push(f); f.load().catch(e => console.warn("BLACK DOT font", family, weight, String(e)));
    } catch (e) { console.warn("BLACK DOT font", family, weight, String(e)); }
  }
  return () => faces.forEach(f => document.fonts.delete(f));
}
function mountBoard(host, relay) {
  const dropFonts = loadFonts();
  const SR = host.shadowRoot || host.attachShadow({ mode: "open" }), life = new AbortController(), on = { signal: life.signal };
  SR.innerHTML = "<style>" + CSS + '</style><div class="app"><header class="top"><div class="top-in"><div class="brand-row">' +
    '<div class="brand"><span class="slate" aria-hidden="true"></span><div><h1>Production Team Board</h1><small>Producer · Creative · Content Creator · Graphic · Editor · Production Support</small></div></div>' +
    '<span class="sync" id="sync"><span class="dot"></span><span id="syncText">กำลังเชื่อมต่อ…</span></span></div>' +
    '<nav class="tabs" id="tabs" aria-label="เมนูหลัก"></nav></div></header>' +
    '<main><div class="notice" id="notice" role="status" hidden></div><div id="view"></div></main>' +
    '<dialog id="dlg"><form id="dlgForm" method="dialog" novalidate></form></dialog><div class="toast" id="toast" role="status" hidden></div></div>';
  const $ = s => SR.querySelector(s), app = $(".app"), dlg = $("#dlg"), form = $("#dlgForm");
  const paintMode = () => { host.dataset.mode = document.documentElement.dataset.colorMode === "dark" ? "dark" : "light"; };
  paintMode();
  const modeWatch = new MutationObserver(paintMode);
  modeWatch.observe(document.documentElement, { attributes: true, attributeFilter: ["data-color-mode"] });
  // Typing in the board must not set off Buzz's single-key shortcuts.
  app.addEventListener("keydown", e => { if (!e.metaKey && !e.ctrlKey && (dlg.open || e.target.matches("input,textarea,select"))) e.stopPropagation(); });

  let toastT = 0, said = false;
  function toast(t) { said = true; const el = $("#toast"); (dlg.open ? dlg : app).append(el); el.textContent = t; el.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => { el.hidden = true; }, 3200); }

  // Personal view settings stay on this device; the board's data never does.
  const pref = { get(k) { try { return localStorage.getItem("blackdot." + k); } catch (e) { return null; } }, set(k, v) { try { localStorage.setItem("blackdot." + k, v); } catch (e) { /* not kept */ } } };
  let canWrite = false, view = "", pending = false, dead = false;
  const store = createStore(relay, changed), core = createCore(store, toast);
  const { S, todayISO, find, TEAMS, STATUSES, STEP_GROUPS, ALL_STEPS, STEP_ST, TAPE, PRIOS, PSTAT, TH_M, TH_MF, TH_WD, EVK, ST3, STNA, ORDER, ED_KEYS, SPLIT, team, status, member, project, daysBetween, daysLeft, fmtD, isOpen, alertOf, uid, isoOf, sortProjects, projDone, crewOf, stOf, epTape, tieList, workload, st3Label, orderOf, oget, ALLT, findTask, orderProgress, setting, tpl, holidayList, holSet, isoAdd, isWork, nextWork, addWork, wdBetween, tapeDue, spotTarget, teaserTarget, earliestCut, consOf, cutStartOf, internalDateOf, perDateOf, tapeDateOf, planBack, partAs, edNew, fullEnd, cpDateE, perDateE, edBar, editorBars, scheduledProjects, tapeRisk, riskText, jobDue, edConflicts, save, patchDoc, remove, saveProject, deleteProject, saveOrder, saveTask, saveJob, clearQueue, shiftQueue, shiftPart, shiftJob, moveEvent, startQueue, change } = core;
  const VIEWS = ["calendar", "rs", "projects", "board", "editorq", "backup", "tiein", "team"];
  function cleanOrder(o) { if (!Array.isArray(o)) return VIEWS.slice(); const r = o.filter((v, i) => VIEWS.includes(v) && o.indexOf(v) === i); VIEWS.forEach(v => { if (!r.includes(v)) r.push(v); }); return r; }
  let TAB_ORDER = VIEWS.slice(); try { TAB_ORDER = cleanOrder(JSON.parse(pref.get("tabOrder"))); } catch (e) { /* default order */ }
  const UI={gCompact:pref.get("gCompact")!=="0",team:"all",assignee:"",project:"",q:"",mode:"summary",hideDone:false,alert:"",ep:"",pmode:"matrix",ptape:"all",ptie:false,pgroup:pref.get("pgroup")||"air",pq:"",pwho:"",pDone:false,pOpen:{},calY:new Date().getFullYear(),calM:new Date().getMonth(),calShow:{shoot:true,air:true,tape:true,spotd:true,research:true,meeting:true,reserve:false,yindee:false,other:false,due:false},calProj:"",calTape:"all"};

  /* ---------- errors ---------- */
  const FIELD_LABEL = { code: "Job Code", where: "ที่เก็บไฟล์", name: "ชื่อ", team: "ทีม", role: "ตำแหน่ง", contact: "ช่องทางติดต่อ", title: "ชื่อ", status: "สถานะ", s: "สถานะ", tapeType: "ประเภทเทป", tieIns: "Tie-in", shootDate: "วันถ่ายทำ", airDate: "วันออกอากาศ", tapeDate: "วันส่งเทป", spotDate: "วันส่ง SPOT", dueDate: "วันส่งตรวจ C&P", perDate: "วันส่งตรวจพี่เปอร์", crew: "ทีมงาน", note: "หมายเหตุ", deadline: "Deadline", priority: "Priority", assigneeId: "ผู้รับผิดชอบ", assignee: "ผู้รับผิดชอบ", link: "ลิงก์", date: "วันที่", time: "เวลา", place: "สถานที่", cat: "ประเภทคิว", start: "วันเริ่ม", due: "วันส่ง", days: "จำนวนวัน", editorId: "Editor", projectId: "โปรเจกต์", list: "รายการวันหยุด", no: "EP.", steps: "ขั้นตอนงาน" };
  function fieldName(path) {
    const p = path.split("."), g = ORDER.find(x => x.sec === p[0]), it = g && g.items.find(x => x.k === p[1]);
    if (g) return team(g.team).label + " · " + (it ? it.l : FIELD_LABEL[p[1]] || p[1]);
    return FIELD_LABEL[p[0]] || p[0];
  }
  function writeError(e) {
    if (e && e.code === "conflict") return "มีคนเพิ่งแก้: " + [...new Set(e.fields.map(fieldName))].join(", ") + " · กดบันทึกอีกครั้งถ้าต้องการใช้ค่าของคุณ";
    if (e && e.code === "gone") return "รายการนี้ถูกลบไปแล้ว";
    if (e && e.code === "denied") return "คุณมีสิทธิ์ดูอย่างเดียว แก้ไขข้อมูลไม่ได้";
    if (e && e.code === "offline") return "ยังไม่ได้เชื่อมต่อ ลองอีกครั้งเมื่อเชื่อมต่อแล้ว";
    if (e && e.code === "too_large") return "ข้อมูลรายการนี้ใหญ่เกินไป";
    return "บันทึกไม่สำเร็จ ลองอีกครั้ง" + (e && e.message ? " (" + String(e.message).slice(0, 140) + ")" : "");
  }
  /** Runs a change made outside a form; a failure is shown and the view goes back to the saved data. */
  async function act(fn) { try { await fn(); } catch (e) { console.error("BLACK DOT", e); toast(writeError(e)); lastHtml = null; render(); } }

  /* ---------- tabs ---------- */
  function curView() { return view || TAB_ORDER[0]; }
  function go(v) { view = v; render(); }
function renderTabs(){
  const nav=$("#tabs"),v=curView();
  nav.innerHTML=TAB_ORDER.map(k=>'<button class="tab" draggable="true" data-view="'+k+'" aria-current="'+(k===v?"page":"false")+'" title="ลากเพื่อย้ายตำแหน่ง">'+TAB_LABEL[k]+'</button>').join("")+'<button class="tab-sort" id="tabSort" title="จัดเรียงแท็บ">⇅ จัดเรียงแท็บ</button>';
  let dragK=null;
  nav.querySelectorAll(".tab").forEach(b=>{
    b.addEventListener("click",()=>go(b.dataset.view));
    b.addEventListener("dragstart",e=>{dragK=b.dataset.view;e.dataTransfer.effectAllowed="move";e.dataTransfer.setData("text/plain",dragK);b.classList.add("dragging");});
    b.addEventListener("dragend",()=>{b.classList.remove("dragging");nav.querySelectorAll(".tab").forEach(x=>x.classList.remove("drop-before","drop-after"));});
    b.addEventListener("dragover",e=>{if(!dragK||dragK===b.dataset.view)return;e.preventDefault();const r=b.getBoundingClientRect();const after=e.clientX>r.left+r.width/2;b.classList.toggle("drop-after",after);b.classList.toggle("drop-before",!after);});
    b.addEventListener("dragleave",()=>b.classList.remove("drop-before","drop-after"));
    b.addEventListener("drop",e=>{e.preventDefault();const after=b.classList.contains("drop-after");b.classList.remove("drop-before","drop-after");if(!dragK||dragK===b.dataset.view)return;
      const o=TAB_ORDER.filter(x=>x!==dragK);let i=o.indexOf(b.dataset.view);if(after)i++;o.splice(i,0,dragK);setTabOrder(o);});
  });
  $("#tabSort").addEventListener("click",openTabSort);
}
  function setTabOrder(o) { TAB_ORDER = cleanOrder(o); renderTabs(); pref.set("tabOrder", JSON.stringify(TAB_ORDER)); }

  /* ---------- render ---------- */
  let lastHtml = null, lastView = null;
  function changed() {
    if (dead) return;
    const s = store.state, name = "#" + (s.channel ? s.channel.name : CHANNEL_NAME);
    core.refresh(); canWrite = s.canWrite;
    const status = {
      live: ["live", s.mode === "sync" ? "ซิงก์แบบเรียลไทม์" : "ซิงก์แล้ว"], connecting: ["", "กำลังเชื่อมต่อ…"], stale: ["warn", "กำลังเชื่อมต่อใหม่…"],
      offline: ["warn", "ยังไม่ได้เชื่อมต่อ"], error: ["warn", "โหลดข้อมูลไม่ได้"], restricted: ["warn", "ไม่มีสิทธิ์ดู"], nochannel: ["warn", "ไม่พบช่องข้อมูล"],
    }[s.phase];
    $("#sync").className = "sync " + status[0]; $("#syncText").textContent = status[1] + (s.channel ? " · " + name : "");
    const note = s.phase === "nochannel" ? "ไม่พบช่อง " + name + " ในชุมชนนี้ หรือคุณยังไม่ได้เป็นสมาชิกของช่อง (ถ้าเป็นช่องส่วนตัว)"
      : s.phase === "restricted" ? "คุณไม่มีสิทธิ์ดูข้อมูลในช่อง " + name
      : s.phase === "error" ? "โหลดข้อมูลไม่สำเร็จ กำลังลองใหม่ (" + s.error.slice(0, 140) + ")"
      : s.phase === "stale" ? "การเชื่อมต่อขาด ข้อมูลที่เห็นอาจยังไม่อัปเดต"
      : s.phase === "live" && !s.canWrite ? "คุณดูได้อย่างเดียว ถ้าต้องการแก้ไขให้เข้าร่วมช่อง " + name : "";
    $("#notice").textContent = note; $("#notice").hidden = !note;
    app.classList.toggle("ro", !canWrite);
    render();
  }
  const keyOf = el => { const a = el && [...el.attributes].filter(x => x.name.startsWith("data-")); return a && a.length ? el.tagName + a.map(x => "[" + x.name + '="' + CSS_ESC(x.value) + '"]').join("") : ""; };
  const CSS_ESC = v => v.replace(/["\\]/g, "\\$&");
  function render() {
    const v = curView(), el = $("#view");
    if (!$("#tabs").children.length) renderTabs(); else SR.querySelectorAll("#tabs .tab").forEach(b => b.setAttribute("aria-current", b.dataset.view === v ? "page" : "false"));
    // Someone else's change must not pull a bar or card out of this person's hand.
    if (el.querySelector(".dragging")) { pending = true; return; }
    let html = "";
    if (store.state.loaded) {
      try { html = v === "calendar" ? vCalendar() : v === "editorq" ? vEditorQ() : v === "board" ? vBoard() : v === "projects" ? vProjects() : v === "backup" ? vBackup() : v === "tiein" ? vTiein() : v === "rs" ? vRS() : vTeam(); }
      catch (e) { console.error("BLACK DOT view failed", e); html = '<div class="panel"><p class="empty">แสดงหน้านี้ไม่ได้ (' + esc(e && e.message) + ")</p></div>"; }
    }
    const key = v + canWrite + html; if (key === lastHtml) return; lastHtml = key; // nothing visible changed
    const keep = {}, sy = host.scrollTop, at = SR.activeElement, inView = at && el.contains(at), id = inView && at.id, sel = inView && keyOf(at), val = id && at.matches("input") && at.type === "search" ? [at.value, at.selectionStart, at.selectionEnd] : null;
    el.querySelectorAll("[data-keep]").forEach(x => { keep[x.dataset.keep] = [x.scrollLeft, x.scrollTop]; });
    el.innerHTML = html;
    el.querySelectorAll("[data-keep]").forEach(x => { const k = keep[x.dataset.keep]; if (k) { x.scrollLeft = k[0]; x.scrollTop = k[1]; } });
    if (html) wire(v);
    host.scrollTop = v === lastView ? sy : 0; lastView = v;
    if (inView) {
      const back = id ? SR.getElementById(id) : sel ? el.querySelector(sel) : null;
      if (back) { if (val) back.value = val[0]; back.focus({ preventScroll: true }); if (val) try { back.setSelectionRange(val[1], val[2]); } catch (e) { /* not a text field */ } }
    }
  }
  const settle = () => { if (pending) setTimeout(() => { if (!dead && pending) { pending = false; render(); } }, 60); };
  ["pointerup", "pointercancel", "dragend"].forEach(t => app.addEventListener(t, settle));

  /* ---------- views (from the original board) ---------- */
const TAB_LABEL={calendar:"ปฏิทินคิว",projects:"โปรเจกต์",board:"งานทั้งหมด",editorq:"คิว Editor",backup:"Backup",rs:"Research & Shooting",tiein:"Tie-in ลูกค้า",team:"ทีม"};
const esc=v=>String(v??"").replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
function duePill(t){
  if(t.status==="done")return '<span class="pill done">เสร็จแล้ว</span>';
  if(!t.deadline)return '<span class="pill ok">ไม่มีกำหนด</span>';
  const d=daysLeft(t.deadline),a=alertOf(t);
  if(!a)return '<span class="pill ok">'+fmtD(t.deadline)+'</span>';
  const txt=d<0?"เลย "+(-d)+" วัน":d===0?"ส่งวันนี้":d===1?"พรุ่งนี้":"อีก "+d+" วัน";
  return '<span class="pill '+a+'" title="Deadline '+fmtD(t.deadline)+'">'+txt+'</span>';
}
function prioTag(p){const x=PRIOS.find(o=>o.k===Number(p));return x?'<span class="prio p'+x.k+'">'+x.l+'</span>':"";}
function chip(tk){const t=team(tk);return '<span class="chip" style="--c:'+t.c+'">'+esc(t.label)+'</span>';}
function initials(n){const s=String(n||"?").trim();return esc(s.slice(0,1).toUpperCase());}
function nameTags(list){
  if(!list.length)return '<span class="none">ยังไม่ระบุ</span>';
  return '<span class="names">'+list.map(x=>{const m=member(x.id);return '<span class="nm'+(x.assigned?"":" ghost")+'" title="'+(x.assigned?"ทีมงานประจำโปรเจกต์":"มีงานในโปรเจกต์นี้ แต่ยังไม่ได้ใส่เป็นทีมงานประจำ")+'"><span class="av" style="--tc:'+team(m.team).c+'">'+initials(m.name)+'</span>'+esc(m.name)+(x.n?' <em>'+x.n+'</em>':"")+'</span>';}).join("")+'</span>';
}
function tapeBadge(k){if(!k)return "";const x=TAPE.find(o=>o.k===k);return x?'<span class="tape-b '+x.k+'">'+x.l+'</span>':"";}
function tieBadges(p){return tieList(p).map(t=>'<span class="tie-b" title="Tie-in">Tie-in '+esc(t)+'</span>').join("");}
function tapeLeft(p){const t=tapeDateOf(p);if(!t||p.status==="ส่งงานแล้ว")return "";const d=daysLeft(t);return '<small class="'+(d<0?"bad":d<=3?"warn":"")+'">ส่งเทป '+fmtD(t)+(p.tapeDate?"":" (พุธ)")+' · '+(d<0?"เลย "+(-d)+" วัน":d===0?"วันนี้":"อีก "+d+" วัน")+'</small>';}
function supBadge(p){const r=tapeRisk(p);if(!r)return "";return '<span class="pill '+(r.lvl==="late"?"overdue":"soon")+'" title="'+esc(riskText(r))+'">'+(r.lvl==="late"?"⚠ เวลาไม่พอ":"⚠ ต้องบีบเวลา")+'</span>';}
function opts(list,sel){return list.map(o=>'<option value="'+esc(o.v)+'"'+(String(o.v)===String(sel??"")?" selected":"")+'>'+esc(o.l)+'</option>').join("");}
function f(label,html,full){return '<div class="field'+(full?" full":"")+'"><label>'+label+'</label>'+html+'</div>';}
function calEvents(){
  const out=[];const okP=p=>p&&(!UI.calProj||p.id===UI.calProj)&&(UI.calTape==="all"||(p.tapeType||"normal")===UI.calTape||S.episodes.some(e=>e.projectId===p.id&&epTape(e)===UI.calTape));
  S.episodes.forEach(e=>{const p=project(e.projectId);if(!p||(UI.calProj&&p.id!==UI.calProj))return;const tt=epTape(e)||"normal";if(UI.calTape!=="all"&&tt!==UI.calTape)return;
    const lab='EP.'+e.no+' · '+p.name+(e.title?' · '+e.title:'');
    if(e.shootDate&&UI.calShow.shoot)out.push({date:e.shootDate,kind:"shoot",label:lab,cl:tt==="client",ref:"ep",id:e.id,field:"shootDate"});
    if(e.airDate&&UI.calShow.air)out.push({date:e.airDate,kind:"air",label:lab,cl:tt==="client",ref:"ep",id:e.id,field:"airDate"});});
  S.projects.forEach(p=>{if(!okP(p))return;const tt=p.tapeType||"normal";if(UI.calTape!=="all"&&tt!==UI.calTape)return;
    if(p.shootDate&&UI.calShow.shoot&&!S.episodes.some(e=>e.projectId===p.id&&e.shootDate===p.shootDate))out.push({date:p.shootDate,kind:"shoot",label:p.name,cl:tt==="client",ref:"proj",id:p.id,field:"shootDate"});
    if(p.airDate&&UI.calShow.air&&!S.episodes.some(e=>e.projectId===p.id&&e.airDate===p.airDate))out.push({date:p.airDate,kind:"air",label:p.name,cl:tt==="client",ref:"proj",id:p.id,field:"airDate"});
    });
  if(UI.calTape==="all")S.queues.forEach(q=>{if(!q.date)return;const k=q.cat==="yindee"||q.cat==="research"||q.cat==="meeting"||q.cat==="shootx"?q.cat:"other";if(!UI.calShow[k==="shootx"?"shoot":k])return;out.push({date:q.date,kind:k,label:(q.time?q.time+" ":"")+(q.title||"คิว")+(q.place?" @"+q.place:""),cl:false,ref:"q",id:q.id,field:"date"});});
  if(UI.calShow.spotd)S.projects.forEach(p=>{if(p.status==="ส่งงานแล้ว"||!(p.airDate||p.spotDate))return;const t=spotTarget(p.airDate,p.spotDate);const tt=p.tapeType||"normal";if(UI.calTape!=="all"&&tt!==UI.calTape)return;out.push({date:t,kind:"spotd",label:p.name,cl:tt==="client",ref:"proj",id:p.id,field:"spotDate"});});
  if(UI.calShow.tape)S.projects.forEach(p=>{const t=tapeDateOf(p);if(!t||p.status==="ส่งงานแล้ว")return;const tt=p.tapeType||"normal";if(UI.calTape!=="all"&&tt!==UI.calTape)return;out.push({date:t,kind:"tape",label:p.name,cl:tt==="client",ref:"proj",id:p.id,field:"tapeDate"});});
  if(UI.calShow.reserve)S.orders.forEach(o=>{const p=project(o.id);if(!p)return;const tt=p.tapeType||"normal";if(UI.calTape!=="all"&&tt!==UI.calTape)return;const r=oget(o,"creative","reserve");if(r.date)out.push({date:r.date,kind:"reserve",label:(r.mode==="online"?"Online · ":"On site · ")+p.name,cl:tt==="client",ref:"order",id:o.id,field:"reserve"});});
  const ord={shoot:0,shootx:0.1,air:1,spotd:1.2,tape:1.5,reserve:2,research:2.5,meeting:2.6,yindee:3,other:4,due:5};
  return out.sort((a,b)=>a.date.localeCompare(b.date)||ord[a.kind]-ord[b.kind]||a.label.localeCompare(b.label,"th"));
}
function evChip(ev,i){return '<button class="ev '+ev.kind+(ev.cl?" cl":"")+'" draggable="'+canWrite+'" data-ev="'+i+'" title="'+esc(EVK[ev.kind]+": "+ev.label+(ev.cl?" (เทปลูกค้า)":""))+'">'+(ev.kind==="other"?"":'<b>'+EVK[ev.kind]+'</b> ')+esc(ev.label)+'</button>';}
let CAL_EVS=[];
function vCalendar(){
  const y=UI.calY,m=UI.calM,first=new Date(y,m,1),start=new Date(y,m,1-first.getDay());
  const last=new Date(y,m+1,0),weeks=Math.ceil((first.getDay()+last.getDate())/7);
  const evs=calEvents();CAL_EVS=evs;const by={};evs.forEach((e,i)=>{(by[e.date]=by[e.date]||[]).push(i);});
  const today=todayISO();
  let grid='<div class="cal" role="grid">'+TH_WD.map(d=>'<div class="dh">'+d+'</div>').join("");
  for(let k=0;k<weeks*7;k++){const d=new Date(start);d.setDate(start.getDate()+k);const iso=isoOf(d);const dow=d.getDay();
    grid+='<div class="day'+(d.getMonth()!==m?" out":"")+(iso===today?" today":"")+(dow===0||dow===6?" we":"")+'" data-day="'+iso+'" aria-label="'+d.getDate()+' '+TH_MF[d.getMonth()]+'"><span class="dn">'+d.getDate()+'</span><span class="add" aria-hidden="true">+</span>'+(by[iso]||[]).map(i=>evChip(evs[i],i)).join("")+'</div>';}
  grid+='</div>';
  const ahead=evs.map((e,i)=>[e,i]).filter(([e])=>{const dl=daysBetween(today,e.date);return dl>=0&&dl<=21;});
  const ag={};ahead.forEach(([e,i])=>{(ag[e.date]=ag[e.date]||[]).push(i);});
  const agenda='<div class="panel"><h3>คิว 3 สัปดาห์ข้างหน้า</h3><div class="agenda">'+(Object.keys(ag).length?Object.keys(ag).sort().map(dt=>{const d=new Date(dt+"T00:00:00");return '<div class="ag"><div class="d'+(dt===today?" today":"")+'"><b>'+d.getDate()+'</b><small>'+TH_WD[d.getDay()]+' '+TH_M[d.getMonth()]+'</small></div><div class="evs">'+ag[dt].map(i=>evChip(evs[i],i)).join("")+'</div></div>';}).join(""):'<p class="empty">ยังไม่มีคิวถ่ายทำหรือออกอากาศใน 3 สัปดาห์นี้</p>')+'</div></div>';
  const kinds=Object.keys(EVK).filter(k=>k!=="due"&&k!=="per"&&k!=="reserve"&&k!=="other"&&k!=="yindee"&&k!=="shootx").map(k=>'<button class="fchip" data-calkind="'+k+'" aria-pressed="'+!!UI.calShow[k]+'">'+EVK[k]+'</button>').join("");
  const projSel='<select id="calProj" aria-label="โปรเจกต์"><option value="">ทุกโปรเจกต์</option>'+S.projects.map(p=>'<option value="'+esc(p.id)+'"'+(UI.calProj===p.id?" selected":"")+'>'+esc(p.name)+'</option>').join("")+'</select>';
  const tapeSel='<select id="calTape" aria-label="ประเภทเทป"><option value="all">ทุกประเภทเทป</option>'+TAPE.map(t=>'<option value="'+t.k+'"'+(UI.calTape===t.k?" selected":"")+'>'+t.l+'</option>').join("")+'</select>';
  return '<div class="sec-h"><h2>ปฏิทินคิว</h2><p>คลิกช่องวันที่เพื่อเพิ่มคิวถ่ายทำหรือออกอากาศ · คลิกคิวเพื่อดูหรือแก้รายละเอียด · ลากคิวไปวางวันอื่นเพื่อเลื่อนวัน · กดปุ่มถ่ายทำ / ออกอากาศ / ส่ง SPOT / ส่งเทป / Research / Meeting เพื่อเลือกว่าจะแสดงคิวประเภทไหน · วันถ่ายทำและวันออกอากาศที่ใส่ในโปรเจกต์หรือเทปจะขึ้นที่นี่อัตโนมัติ</p></div>'+
    '<div class="cal-bar"><button class="btn sm" data-calnav="-1" aria-label="เดือนก่อน">‹</button><h3>'+TH_MF[m]+' '+(y+543)+'</h3><button class="btn sm" data-calnav="1" aria-label="เดือนถัดไป">›</button><button class="btn sm" data-calnav="0">เดือนนี้</button><span style="flex:1"></span>'+kinds+tapeSel+'</div>'+
    '<div class="calkey"><span><i style="background:var(--c-shoot)"></i>ถ่ายทำ</span><span><i style="background:var(--c-air)"></i>ออกอากาศ</span><span><i style="background:#7C3AED"></i>ส่ง SPOT</span><span><i style="background:var(--ink)"></i>ส่งเทป</span><span><i style="background:#0E7490"></i>Research</span><span><i style="background:#DB2777"></i>Meeting</span><span><i style="background:var(--surface);box-shadow:inset 3px 0 0 var(--danger);border:1px solid var(--line)"></i>เทปลูกค้า</span></div>'+
    grid+agenda;
}
function filtered(){
  const q=UI.q.trim().toLowerCase();
  return ALLT().filter(t=>(UI.team==="all"||t.team===UI.team)&&(!UI.assignee||t.assigneeId===UI.assignee)&&(!UI.project||t.projectId===UI.project)&&(!UI.ep||!UI.project||t.episodeId===UI.ep)&&(!UI.hideDone||t.status!=="done")&&
    (!UI.alert||(UI.alert==="overdue"?alertOf(t)==="overdue":UI.alert==="week"?(isOpen(t)&&t.deadline&&daysLeft(t.deadline)>=0&&daysLeft(t.deadline)<=7):UI.alert==="review"?(t.status==="review"||t.status==="client"):true))&&
    (!q||[t.title,t.type,t.note,(member(t.assigneeId)||{}).name,(project(t.projectId)||{}).name].join(" ").toLowerCase().includes(q)));
}
function airPanel(){
  const L=S.projects.filter(p=>p.airDate&&p.status!=="ส่งงานแล้ว"&&daysLeft(p.airDate)<=14).map(p=>{const o=orderOf(p.id),pr=orderProgress(o);return {p,o,pr};})
    .filter(x=>!x.o||x.pr.d<x.pr.t).sort((a,b)=>a.p.airDate.localeCompare(b.p.airDate));
  if(!L.length)return "";
  return '<div class="panel"><h3>ใกล้ออกอากาศ (ภายใน 14 วัน) แต่ใบงานยังไม่ครบ</h3><div class="rows">'+L.map(({p,o,pr})=>{const d=daysLeft(p.airDate);
    const pill=d<0?'<span class="pill overdue">เลยวันออกอากาศ '+(-d)+' วัน</span>':d<=3?'<span class="pill soon">'+(d===0?"ออกอากาศวันนี้":"อีก "+d+" วัน")+'</span>':'<span class="pill ok">อีก '+d+' วัน</span>';
    const chips=o?Object.keys(pr.left).map(tk=>'<span class="chip" style="--c:'+team(tk).c+'">'+esc(team(tk).label)+' เหลือ '+pr.left[tk]+'</span>').join(" "):'<span class="pill soon">ยังไม่ได้กรอกใบงาน</span>';
    return '<div class="row" data-order="'+esc(p.id)+'" tabindex="0"><span class="num" style="font-weight:600">'+(o&&pr.t?Math.round(pr.d/pr.t*100):0)+'%</span><div class="t"><div>'+esc(p.name)+' '+tapeBadge(p.tapeType||"normal")+tieBadges(p)+' '+supBadge(p)+'</div><small style="display:flex;gap:4px;flex-wrap:wrap;margin-top:3px">'+chips+'</small></div><span style="white-space:nowrap"><span class="num">ออกอากาศ '+fmtD(p.airDate)+'</span> '+pill+'</span></div>';}).join("")+'</div></div>';
}
function alertStrip(){
  const T=ALLT();const n={open:T.filter(isOpen).length,overdue:T.filter(t=>alertOf(t)==="overdue").length,week:T.filter(t=>isOpen(t)&&t.deadline&&daysLeft(t.deadline)>=0&&daysLeft(t.deadline)<=7).length,review:T.filter(t=>t.status==="review"||t.status==="client").length};
  const it=(k,l,cls)=>'<button class="kpi kbtn '+cls+'" data-alert="'+k+'" aria-pressed="'+(UI.alert===k)+'"><b>'+n[k==="" ? "open":k]+'</b><span>'+l+'</span></button>';
  return '<div class="kpis">'+it("","งานที่กำลังทำทั้งหมด","")+it("overdue","เลยกำหนด","bad")+it("week","ต้องส่งภายใน 7 วัน","soon")+it("review","รอตรวจ / รอลูกค้า","")+'</div>';
}
function filterBar(){
  const chips=['<button class="fchip" data-fteam="all" aria-pressed="'+(UI.team==="all")+'">ทุกทีม</button>'].concat(TEAMS.map(t=>'<button class="fchip" data-fteam="'+esc(t.key)+'" aria-pressed="'+(UI.team===t.key)+'" style="--c:'+t.c+'"><i></i>'+esc(t.label)+'</button>')).join("");
  const mems=S.members.filter(m=>UI.team==="all"||m.team===UI.team).sort((a,b)=>String(a.name).localeCompare(String(b.name),"th"));
  return '<div class="filters">'+chips+
    '<select id="fAssignee" aria-label="ผู้รับผิดชอบ"><option value="">ทุกคน</option>'+mems.map(m=>'<option value="'+esc(m.id)+'"'+(UI.assignee===m.id?" selected":"")+'>'+esc(m.name)+'</option>').join("")+'</select>'+
    '<select id="fProject" aria-label="โปรเจกต์"><option value="">ทุกโปรเจกต์</option>'+S.projects.map(p=>'<option value="'+esc(p.id)+'"'+(UI.project===p.id?" selected":"")+'>'+esc(p.name)+'</option>').join("")+'</select>'+
    (UI.project?'<select id="fEp" aria-label="เทป"><option value="">ทุกเทป</option>'+S.episodes.filter(e=>e.projectId===UI.project).sort((a,b)=>(Number(a.no)||0)-(Number(b.no)||0)).map(e=>'<option value="'+esc(e.id)+'"'+(UI.ep===e.id?" selected":"")+'>EP.'+esc(e.no)+'</option>').join("")+'</select>':"")+
    '<input id="fQ" class="grow" type="search" placeholder="ค้นหาชื่องาน, คน, โปรเจกต์" value="'+esc(UI.q)+'" aria-label="ค้นหา">'+
    '<label style="font-size:13px;display:inline-flex;gap:6px;align-items:center"><input type="checkbox" id="fHide"'+(UI.hideDone?" checked":"")+'> ซ่อนงานที่เสร็จ</label>'+
    '<div class="seg" role="group" aria-label="มุมมอง"><button data-mode="summary" aria-pressed="'+(UI.mode==="summary")+'">ตารางสรุป</button><button data-mode="project" aria-pressed="'+(UI.mode==="project")+'">แยกตามโปรเจกต์</button></div></div>';
}
function taskLine(t){const s=status(t.status),m=member(t.assigneeId),e=t.episodeId&&S.episodes.find(x=>x.id===t.episodeId);
  return '<div class="tl" data-task="'+esc(t.id)+'" tabindex="0" style="--tc:'+team(t.team).c+'">'+chip(t.team)+'<div class="t"><b>'+(e?'<span class="num" style="color:var(--muted);font-weight:600">EP.'+esc(e.no)+'</span> ':"")+esc(t.title)+'</b><small>'+esc(m?m.name:"ยังไม่มอบหมาย")+(t.type?" · "+esc(t.type):"")+'</small></div>'+prioTag(t.priority)+'<span class="chip" style="--c:'+s.c+'">'+s.l+'</span>'+duePill(t)+'</div>';}
function secCell(o,g){
  if(!o)return {cls:"none",txt:"—",sub:""};
  let t=0,d=0,doing=0,late=0;
  g.items.forEach(it=>{if(!it.st)return;const v=oget(o,g.sec,it.k),st=v.s||"todo";if(st==="na")return;t++;if(st==="done")d++;else{if(st==="doing")doing++;const due=v.due||v.date;if(due){const dl=daysLeft(due);if(dl<0)late=Math.max(late,-dl);}}});
  const m0=member((o[g.sec]||{}).assignee),xs=g.sec==="editor"?Object.keys(SPLIT).map(k=>[k,partAs(o,k)]).filter(x=>x[1]):[],m=m0||xs.length?{name:(m0?m0.name:"—")+xs.map(([k,a])=>" · "+SPLIT[k].sh+": "+((member(a)||{}).name||"?")).join("")}:null;
  if(!t)return {cls:"none",txt:"—",sub:m?m.name:""};
  if(late)return {cls:"late",txt:"เลย "+late+" วัน",sub:m?m.name:"",n:d+"/"+t};
  if(d===t)return {cls:"done",txt:"ครบ",sub:m?m.name:""};
  if(d||doing)return {cls:"doing",txt:d+"/"+t,sub:m?m.name:""};
  return {cls:"todo",txt:"0/"+t,sub:m?m.name:""};
}
function summaryTable(){
  const q=UI.q.trim().toLowerCase();
  let P=sortProjects(S.projects).filter(p=>(!UI.project||p.id===UI.project)&&(!q||String(p.name).toLowerCase().includes(q)));
  P=[...P].sort((a,b)=>(a.airDate||"9999").localeCompare(b.airDate||"9999"));
  if(UI.hideDone)P=P.filter(p=>{const o=orderOf(p.id),pr=orderProgress(o);return !o||pr.d<pr.t;});
  const G=ORDER.filter(g=>UI.team==="all"||g.team===UI.team);
  const head='<tr><th class="sp">เทป</th><th>ออกอากาศ</th>'+G.map(g=>'<th style="--tc:'+team(g.team).c+'" class="st-h">'+esc(team(g.team).label)+'</th>').join("")+'</tr>';
  const rows=P.map(p=>{const o=orderOf(p.id),d=daysLeft(p.airDate);
    const air=p.airDate?'<span class="num">'+fmtD(p.airDate)+'</span>'+(d!==null&&p.status!=="ส่งงานแล้ว"?'<small class="'+(d<0?"bad":d<=3?"warn":"")+'">'+(d<0?"เลย "+(-d)+" วัน":d===0?"วันนี้":"อีก "+d+" วัน")+'</small>':"")+tapeLeft(p):(p.tapeDate?tapeLeft(p):'<span class="none">—</span>');
    return '<tr><td class="sp"><button class="sp-name" data-order="'+esc(p.id)+'">'+esc(p.name)+'</button><div class="sp-tags">'+tapeBadge(p.tapeType||"normal")+tieBadges(p)+(o?"":'<span class="pill soon">ยังไม่กรอกใบงาน</span>')+'</div></td><td class="sa">'+air+'</td>'+
      G.map(g=>{const c=secCell(o,g);const rk=g.sec==="editor"?tapeRisk(p):null;return '<td class="sc"'+(rk?' title="'+esc(riskText(rk))+'"':"")+'><button class="scell '+c.cls+'" data-order="'+esc(p.id)+'" data-osec="'+g.sec+'" title="'+esc(team(g.team).label+" · "+p.name)+'"><span class="sdot"></span><b>'+esc(c.txt)+'</b>'+(c.n?'<small class="num">'+c.n+'</small>':"")+'</button><div class="sname">'+esc(c.sub||"—")+'</div>'+(rk?'<div class="srisk '+rk.lvl+'">'+(rk.lvl==="late"?"⚠ เวลาไม่พอ":"⚠ ต้องบีบเวลา")+'</div>':"")+'</td>';}).join("")+'</tr>';}).join("");
  const gen=S.tasks.filter(t=>(!t.projectId||!project(t.projectId))&&isOpen(t)).length;
  return '<div class="stlegend"><span><i class="sdot-l done"></i>เสร็จครบ</span><span><i class="sdot-l doing"></i>กำลังทำ (เสร็จ/ทั้งหมด)</span><span><i class="sdot-l todo"></i>ยังไม่เริ่ม</span><span><i class="sdot-l late"></i>มีชิ้นที่เลยกำหนด</span><span>· คลิกช่องเพื่อเปิดใบงานส่วนนั้น</span></div>'+
    '<div class="tablewrap"><table class="sum"><thead>'+head+'</thead><tbody>'+(rows||'<tr><td colspan="'+(G.length+2)+'" class="empty" style="padding:14px">ยังไม่มีโปรเจกต์</td></tr>')+'</tbody></table></div>'+
    (gen?'<p class="none" style="margin:0;font-size:13px">มีงานทั่วไปที่ยังไม่เสร็จ '+gen+' งาน · ดูได้ที่มุมมอง "แยกตามโปรเจกต์"</p>':"");
}
function projSection(p,T,filt){
  if(!p)return '<section class="psec"><div class="psec-h"><div class="psec-t"><h3>งานทั่วไป</h3><small>งานที่ไม่ได้ผูกกับโปรเจกต์</small></div><button class="btn sm needs-write" data-addtaskproj="">+ งาน</button></div><div class="psec-b">'+(T.length?T.map(taskLine).join(""):'<p class="empty">ยังไม่มีงาน</p>')+'</div></section>';
  const all=ALLT().filter(t=>t.projectId===p.id),dn=all.filter(t=>t.status==="done").length,pc=all.length?Math.round(dn/all.length*100):0;
  const d=daysLeft(p.dueDate),late=d!==null&&d<0&&p.status!=="ส่งงานแล้ว";
  const crew=TEAMS.map(tm=>{const c=crewOf(p,tm.key).filter(x=>x.assigned);return c.length?'<span><b style="color:'+tm.c+'">'+esc(tm.label)+'</b> '+c.map(x=>esc((member(x.id)||{}).name||"")).join(", ")+'</span>':"";}).filter(Boolean).join("");
  const live=p.status==="Production"||p.status==="Post-production";
  return '<section class="psec"><div class="psec-h"><div class="psec-t"><h3>'+esc(p.name)+'</h3><div class="psec-tags">'+tapeBadge(p.tapeType||"normal")+tieBadges(p)+supBadge(p)+'<span class="pstat'+(live?" live":"")+'">'+esc(p.status||"—")+'</span>'+(p.client?'<small>'+esc(p.client)+'</small>':"")+'</div></div>'+
    '<div class="psec-d"><span>ถ่ายทำ <b class="num">'+fmtD(p.shootDate)+'</b></span><span>เริ่มตัด <b class="num">'+fmtD(cutStartOf(p))+'</b></span><span>ส่งตรวจ C&P <b class="num" style="'+(late?"color:var(--danger)":"")+'">'+fmtD(internalDateOf(p))+'</b>'+(d!==null&&p.status!=="ส่งงานแล้ว"?' <small style="'+(late?"color:var(--danger)":"")+'">('+(d<0?"เลย "+(-d)+" วัน":"อีก "+d+" วัน")+')</small>':"")+'</span><span>ส่งตรวจพี่เปอร์ <b class="num">'+fmtD(perDateOf(p))+'</b></span><span>ออกอากาศ <b class="num">'+fmtD(p.airDate)+'</b></span><span>ส่ง SPOT <b class="num">'+fmtD(p.airDate||p.spotDate?spotTarget(p.airDate,p.spotDate):"")+'</b></span><span>ส่งเทป <b class="num">'+fmtD(tapeDateOf(p))+'</b>'+(p.tapeDate?'':' (พุธ)')+'</span></div>'+
    '<div class="psec-a"><span class="prog" style="min-width:150px"><span class="num">'+dn+'/'+all.length+'</span><span class="bar"><i style="width:'+pc+'%"></i></span></span><button class="btn sm'+(orderOf(p.id)?"":" primary")+'" data-order="'+esc(p.id)+'">'+(orderOf(p.id)?"เปิดใบงาน":"กรอกใบงาน")+'</button><button class="btn sm needs-write" data-editproject="'+esc(p.id)+'">แก้ไขโปรเจกต์</button></div></div>'+
    (crew?'<div class="psec-c">'+crew+'</div>':"")+
    (filt?'<div class="psec-b">'+T.map(taskLine).join("")+'</div>':
      '<div class="psec-o">'+orderGrid(p)+'</div>'+((x=>x.length?'<div class="psec-b"><p class="sub-h">งานอื่น ๆ ของโปรเจกต์นี้</p>'+x.map(taskLine).join("")+'</div>':"")(T.filter(t=>!t.virtual||t.job))))+'</section>';
}
function vBoard(){
  const L=filtered();
  let body;
  if(UI.mode==="board"||UI.mode==="list")UI.mode="summary";
  if(UI.mode==="summary"){
    body=summaryTable();
  }else if(UI.mode==="project"){
    const filt=UI.team!=="all"||UI.assignee||UI.q.trim()||UI.alert||UI.ep;
    const srt=(a,b)=>(a.status==="done")-(b.status==="done")||(a.deadline||"9999").localeCompare(b.deadline||"9999")||(Number(a.priority)||9)-(Number(b.priority)||9);
    const P=sortProjects(S.projects).filter(p=>!UI.project||p.id===UI.project);
    const secs=P.map(p=>{const T=L.filter(t=>t.projectId===p.id).sort(srt);if(filt&&!T.length)return "";return projSection(p,T,filt);});
    const gen=L.filter(t=>!t.projectId||!project(t.projectId)).sort(srt);
    if(!UI.project&&(gen.length||!filt))secs.push(projSection(null,gen));
    const out=secs.join("");
    body=out||'<div class="panel"><p class="empty">ไม่พบงานตามตัวกรอง</p></div>';
  }
  return '<div class="sec-h"><h2>งานทั้งหมด</h2><span class="num" style="color:var(--muted)">'+L.length+' งาน</span><button class="btn primary needs-write" data-newtask>+ กรอกใบงาน</button>'+(UI.mode==="summary"?'<p>1 แถว = 1 เทป เรียงตามวันออกอากาศ · แต่ละช่องคือสถานะของตำแหน่งนั้นในใบงาน พร้อมชื่อผู้รับผิดชอบ</p>':"")+(UI.mode==="project"?'<p>แต่ละโปรเจกต์มี 1 ใบงาน กรอกครั้งเดียวครบทุกทีม · คลิกช่องของทีมไหนเพื่อเปิดใบงานที่ส่วนนั้น · ชิ้นงานในใบงานจะขึ้นในตารางสรุปและหน้าทีมอัตโนมัติ · งานที่ไม่ผูกโปรเจกต์อยู่ในหัวข้อ "งานทั่วไป" ท้ายสุด</p>':"")+'</div>'+airPanel()+alertStrip()+filterBar()+body;
}
function projGroups(P){const f=UI.pgroup==="shoot"?"shootDate":"airDate",G={};P.forEach(p=>{const k=p[f]?p[f].slice(0,7):"none";(G[k]=G[k]||[]).push(p);});
  const keys=Object.keys(G).sort((a,b)=>a==="none"?1:b==="none"?-1:a.localeCompare(b));const t=todayISO().slice(0,7),nx=isoAdd(t+"-01",32).slice(0,7);
  return keys.map(k=>{const L=G[k].sort((a,b)=>(a[f]||"").localeCompare(b[f]||"")||(a.airDate||"9999").localeCompare(b.airDate||"9999")||String(a.name).localeCompare(String(b.name),"th"));
    const def=k!=="none"&&k<=nx;const open=k in UI.pOpen?UI.pOpen[k]:def;const lab=k==="none"?(f==="airDate"?"ยังไม่กำหนดวันออกอากาศ":"ยังไม่กำหนดวันถ่ายทำ"):TH_MF[+k.slice(5,7)-1]+" "+(+k.slice(0,4)+543)+(k===t?" · เดือนนี้":"");return {k,L,open,lab};});}
function vProjects(){
  const q=UI.pq.trim().toLowerCase();
  const base=S.projects.filter(p=>(UI.ptape==="all"||(p.tapeType||"normal")===UI.ptape)&&(!UI.ptie||tieList(p).length)&&(!q||String(p.name||"").toLowerCase().includes(q))&&(!UI.pwho||TEAMS.some(tm=>crewOf(p,tm.key).some(x=>x.id===UI.pwho))));
  const nDone=base.filter(projDone).length;
  const P=sortProjects(base.filter(p=>UI.pDone||!projDone(p)));const GR=projGroups(P);
  const dragOn=false;
  const nTie=S.projects.filter(p=>tieList(p).length).length;
  const tf='<div class="filters" style="padding:8px 12px">'+[{k:"all",l:"ทุกประเภท"}].concat(TAPE).map(x=>'<button class="fchip" data-ptape="'+x.k+'" aria-pressed="'+(UI.ptape===x.k)+'">'+x.l+' <span class="num" style="opacity:.7">'+S.projects.filter(p=>x.k==="all"||(p.tapeType||"normal")===x.k).length+'</span></button>').join("")+
    '<button class="fchip" data-ptie aria-pressed="'+!!UI.ptie+'" style="margin-left:auto">มี Tie-in <span class="num" style="opacity:.7">'+nTie+'</span></button></div>'+
    '<div class="filters" style="padding:0 12px 10px;gap:8px;flex-wrap:wrap;align-items:center"><input id="pQ" type="search" placeholder="ค้นหาชื่อเทป…" value="'+esc(UI.pq)+'" style="flex:1;min-width:160px;max-width:280px">'+
    '<select id="pWho" aria-label="กรองตามคน"><option value="">ทุกคน</option>'+TEAMS.map(tm=>{const M=S.members.filter(m=>m.team===tm.key);return M.length?'<optgroup label="'+esc(tm.label)+'">'+M.map(m=>'<option value="'+esc(m.id)+'"'+(UI.pwho===m.id?" selected":"")+'>'+esc(m.name)+'</option>').join("")+'</optgroup>':"";}).join("")+'</select>'+
    '<div class="seg" role="group" aria-label="แบ่งเดือนตาม" style="margin-left:0"><button data-pgroup="air" aria-pressed="'+(UI.pgroup!=="shoot")+'">ตามเดือนออกอากาศ</button><button data-pgroup="shoot" aria-pressed="'+(UI.pgroup==="shoot")+'">ตามเดือนถ่ายทำ</button></div>'+
    '<button class="fchip" data-pdone aria-pressed="'+!!UI.pDone+'" style="margin-left:auto">ดูที่จบแล้ว <span class="num" style="opacity:.7">'+nDone+'</span></button></div>';
  const head='<div class="sec-h"><h2>โปรเจกต์</h2><div class="seg" role="group" aria-label="มุมมอง" style="margin-left:0"><button data-pmode="matrix" aria-pressed="'+(UI.pmode==="matrix")+'">ทีมงานรวม</button><button data-pmode="cards" aria-pressed="'+(UI.pmode==="cards")+'">การ์ด</button></div><button class="btn primary needs-write" data-newproject>+ เพิ่มโปรเจกต์</button></div><div class="sec-h"><p style="margin-top:-6px">แบ่งกลุ่มตามเดือน (กดหัวเดือนเพื่อพับ/กาง) · ซ่อนเทปที่ส่งงานแล้วหรือออกอากาศไปแล้ว กด "ดูที่จบแล้ว" เพื่อแสดง · ในตารางทีมงานรวม ชื่อกรอบทึบคือทีมงานประจำโปรเจกต์ ชื่อกรอบเส้นประคือคนที่มีงานในโปรเจกต์แต่ยังไม่ได้ใส่เป็นทีมงานประจำ ตัวเลขคือจำนวนงานที่ยังไม่เสร็จ</p></div>'+tf;
  if(!P.length)return head+'<div class="panel"><p class="empty">'+(S.projects.length?"ไม่พบเทปตามตัวกรองนี้":'ยังไม่มีโปรเจกต์ กด "+ เพิ่มโปรเจกต์" เพื่อเริ่ม')+'</p></div>';
  const gh=(g,tag,cols)=>tag==="tr"?'<tr class="pgrp" data-pgrp="'+g.k+'"><td colspan="'+cols+'"><button type="button" class="pgrp-b" data-pgrp="'+g.k+'" aria-expanded="'+g.open+'">'+(g.open?"▾":"▸")+' '+esc(g.lab)+' <span class="num">· '+g.L.length+' เทป</span></button></td></tr>':'<div class="pgrp-h"><button type="button" class="pgrp-b" data-pgrp="'+g.k+'" aria-expanded="'+g.open+'">'+(g.open?"▾":"▸")+' '+esc(g.lab)+' <span class="num">· '+g.L.length+' เทป</span></button></div>';
  if(UI.pmode==="matrix"){
    return head+'<div class="tablewrap"><table class="matrix"><thead><tr><th>โปรเจกต์</th>'+TEAMS.map(tm=>'<th class="tm" style="--tc:'+tm.c+'">'+esc(tm.label)+'</th>').join("")+'<th>'+(UI.pgroup==="shoot"?"ถ่ายทำ":"ส่งตรวจ C&P")+'</th><th>ส่งตรวจพี่เปอร์</th><th>ออกอากาศ</th><th></th></tr></thead><tbody>'+
      GR.map(g=>gh(g,"tr",TEAMS.length+5)+(g.open?g.L.map(p=>{const d=daysLeft(p.dueDate);const late=d!==null&&d<0&&p.status!=="ส่งงานแล้ว";
        return '<tr data-openproject="'+esc(p.id)+'" data-pid="'+esc(p.id)+'" draggable="'+dragOn+'"><td class="pn"><b>'+esc(p.name)+'</b><small>'+tapeBadge(p.tapeType||"normal")+tieBadges(p)+' '+esc([p.code,p.client,p.status].filter(Boolean).join(" · "))+'</small></td>'+
        TEAMS.map(tm=>'<td>'+nameTags(crewOf(p,tm.key))+'</td>').join("")+
        '<td class="num" style="white-space:nowrap;'+(late?"color:var(--danger)":"")+'">'+fmtD(UI.pgroup==="shoot"?p.shootDate:internalDateOf(p))+'</td><td class="num" style="white-space:nowrap">'+fmtD(perDateOf(p))+'</td><td class="num" style="white-space:nowrap">'+fmtD(p.airDate)+'</td><td style="white-space:nowrap"><button class="btn sm" data-viewproject="'+esc(p.id)+'">ดูงาน</button> <button class="btn sm needs-write" data-addtaskproj="'+esc(p.id)+'">ใบงาน</button></td></tr>';}).join(""):"")).join("")+'</tbody></table></div>';
  }
  return head+GR.map(g=>gh(g,"div")+(g.open?'<div class="pgrid">'+g.L.map(p=>{
    const L=ALLT().filter(t=>t.projectId===p.id),dn=L.filter(t=>t.status==="done").length,pc=L.length?Math.round(dn/L.length*100):0;
    const od=L.filter(t=>alertOf(t)==="overdue").length,d=daysLeft(p.dueDate);
    const live=p.status==="Production"||p.status==="Post-production";
    const dueTxt=p.status==="ส่งงานแล้ว"?"ส่งแล้ว":d===null?"—":d<0?"เลย "+(-d)+" วัน":"อีก "+d+" วัน";
    return '<div class="pcard" data-pid="'+esc(p.id)+'" draggable="'+dragOn+'"><div class="hd"><div style="margin-right:auto;min-width:0"><span class="code">'+esc(p.code||"")+(p.client?" · "+esc(p.client):"")+'</span><h3>'+esc(p.name)+'</h3><div style="margin-top:4px">'+tapeBadge(p.tapeType||"normal")+tieBadges(p)+'</div></div><span class="pstat'+(live?" live":"")+'">'+esc(p.status||"—")+'</span></div>'+
      '<div class="dates"><div><span>ถ่ายทำ</span><b>'+fmtD(p.shootDate)+'</b></div><div><span>เริ่มตัด</span><b>'+fmtD(cutStartOf(p))+'</b></div><div><span>ส่งตรวจ C&P</span><b style="'+(d!==null&&d<0&&p.status!=="ส่งงานแล้ว"?"color:var(--danger)":"")+'">'+fmtD(internalDateOf(p))+'</b></div><div><span>ส่งตรวจพี่เปอร์</span><b>'+fmtD(perDateOf(p))+'</b></div><div><span>ออกอากาศ</span><b>'+fmtD(p.airDate)+'</b></div><div><span>ส่ง SPOT</span><b>'+fmtD(p.airDate||p.spotDate?spotTarget(p.airDate,p.spotDate):"")+'</b></div><div><span>ส่งเทป</span><b>'+fmtD(tapeDateOf(p))+'</b></div></div>'+
      '<div class="prog"><span class="num">'+dn+'/'+L.length+'</span><span class="bar"><i style="width:'+pc+'%"></i></span><span class="num">'+pc+'%</span></div>'+
      '<div class="crew">'+TEAMS.map(tm=>'<span style="--tc:'+tm.c+'">'+esc(tm.label)+'</span><span>'+nameTags(crewOf(p,tm.key))+'</span>').join("")+'</div>'+
      '<div class="pteams">'+TEAMS.map(tm=>{const n=L.filter(t=>t.team===tm.key&&isOpen(t)).length;return n?'<span class="chip" style="--c:'+tm.c+'">'+esc(tm.label)+' '+n+'</span>':"";}).join("")+(od?'<span class="pill overdue">เลยกำหนด '+od+'</span>':"")+'</div>'+
      '<div style="display:flex;gap:8px;align-items:center"><span style="font-size:12px;color:var(--muted);margin-right:auto">ส่งตรวจ C&P: '+dueTxt+'</span><button class="btn sm" data-viewproject="'+esc(p.id)+'">ดูงาน</button><button class="btn sm needs-write" data-addtaskproj="'+esc(p.id)+'">ใบงาน</button><button class="btn sm needs-write" data-editproject="'+esc(p.id)+'">แก้ไข</button></div></div>';
  }).join("")+'</div>':"")).join("");
}
function vBackup(){
  const today=todayISO(),showDone=!!UI.bkDone,EX=UI.bkKind==="export",KEY=EX?"backupExport":"backup";
  const rows=S.projects.map(p=>{const o=orderOf(p.id),it=oget(o,"producer",KEY),s=it.s||"todo",pr=member(((o&&o.producer)||{}).assignee)||(crewOf(p,"Producer")[0]&&member(crewOf(p,"Producer")[0].id));
    const ref=EX?tapeDateOf(p):p.shootDate,shot=ref&&ref<=today,ago=shot?daysBetween(ref,today):null,late=s!=="done"&&s!=="na"&&shot&&ago>=(EX?1:2);return {p,o,it,s,pr,shot,ago,late};});
  const cnt=k=>rows.filter(r=>r.s===k).length,lateN=rows.filter(r=>r.late).length;
  const L=rows.filter(r=>showDone||(r.s!=="done"&&r.s!=="na")).sort((a,b)=>(b.late-a.late)||((EX?tapeDateOf(a.p):a.p.shootDate)||"9999").localeCompare((EX?tapeDateOf(b.p):b.p.shootDate)||"9999")||String(a.p.name).localeCompare(String(b.p.name),"th"));
  const pill=r=>r.s==="done"?'<span class="bk-st done">ทำแล้ว</span>':r.s==="doing"?'<span class="bk-st doing">กำลังดำเนินการ</span>':r.s==="na"?'<span class="bk-st na">ไม่มี</span>':'<span class="bk-st todo">ยังไม่ได้ทำ</span>';
  const link=u=>/^https?:\/\//.test(u||"")?'<a href="'+esc(u)+'" target="_blank" rel="noopener">เปิด ↗</a>':"";
  const body=L.map(r=>'<tr'+(r.late?' class="bk-late"':"")+'><td class="sp"><b>'+esc(r.p.name)+'</b><div class="sp-tags">'+tapeBadge(r.p.tapeType||"normal")+'</div></td>'+
    '<td><span class="num">'+((EX?tapeDateOf(r.p):r.p.shootDate)?fmtD(EX?tapeDateOf(r.p):r.p.shootDate):'<span class="none">—</span>')+'</span>'+(r.late?'<small class="bad">'+(EX?"ส่งเทปแล้ว ":"ถ่ายแล้ว ")+r.ago+' วัน ยังไม่ backup</small>':r.shot&&r.s!=="done"&&r.s!=="na"?'<small class="warn">'+(EX?"ถึงวันส่งเทปแล้ว":"ถ่ายแล้ว")+'</small>':"")+'</td>'+
    '<td>'+(r.pr?esc(r.pr.name):'<span class="none">—</span>')+'</td><td>'+pill(r)+'</td>'+
    '<td><span class="num">'+(r.it.date?fmtD(r.it.date):'<span class="none">—</span>')+'</span></td>'+
    '<td class="bk-where">'+(r.it.where?esc(r.it.where):'<span class="none">—</span>')+' '+link(r.it.link)+'</td>'+
    '<td><button class="btn sm needs-write" data-bk="'+esc(r.p.id)+'" data-bkkey="'+KEY+'">แก้ไข</button></td></tr>').join("");
  return '<div class="sec-h"><h2>Backup</h2><p>'+(EX?'สถานะการ backup ไฟล์ export (ไฟล์ Final ที่ส่งช่อง / YouTube / SPOT / Teaser) ของแต่ละเทป · แถวสีแดง = เลยวันส่งเทปแล้วแต่ยังไม่ backup':'สถานะการ backup footage ของแต่ละเทป · แถวสีแดง = ถ่ายทำไปแล้ว 2 วันขึ้นไปแต่ยังไม่ backup')+' · ข้อมูลตรงกับใบงานส่วน Producer</p></div>'+
    '<div class="qtabs" role="tablist" style="margin-bottom:14px"><button role="tab" data-bkkind="footage" aria-selected="'+!EX+'">Backup Footage</button><button role="tab" data-bkkind="export" aria-selected="'+EX+'">Backup Export</button></div>'+
    '<div class="kpis"><div class="kpi"><b>'+cnt("todo")+'</b><span>ยังไม่ได้ทำ</span></div><div class="kpi"><b>'+cnt("doing")+'</b><span>กำลังดำเนินการ</span></div><div class="kpi"><b>'+cnt("done")+'</b><span>ทำแล้ว</span></div><div class="kpi"'+(lateN?' style="border-color:var(--danger)"':"")+'><b'+(lateN?' style="color:var(--danger)"':"")+'>'+lateN+'</b><span>'+(EX?"เลยวันส่งเทป ยังไม่ backup":"ถ่ายแล้วยังไม่ backup")+'</span></div></div>'+
    '<div class="cal-bar" style="margin-top:14px"><button class="btn sm'+(showDone?" on":"")+'" data-bkdone>'+(showDone?"✓ ":"")+'แสดงเทปที่ backup แล้ว</button></div>'+
    '<div class="tablewrap"><table class="sum bk"><thead><tr><th class="sp">เทป</th><th>'+(EX?"วันส่งเทป":"วันถ่ายทำ")+'</th><th>Producer</th><th>สถานะ</th><th>Backup</th><th>ที่เก็บไฟล์</th><th></th></tr></thead><tbody>'+
    (body||'<tr><td colspan="7" class="empty" style="padding:14px">'+(rows.length?"ทุกเทป backup ครบแล้ว":"ยังไม่มีโปรเจกต์")+'</td></tr>')+'</tbody></table></div>';
}
function tieKey(x){return String(x||"").trim().toLowerCase();}
function tieContracts(){const l=setting("tieins").list;return Array.isArray(l)?l.filter(c=>c&&c.brand):[];}
function vTiein(){
  const today=todayISO(),C=tieContracts(),seen=new Set(C.map(c=>tieKey(c.brand)));
  const tapes=(k,c)=>{const X=new Map(((c&&Array.isArray(c.tapes))?c.tapes:[]).filter(t=>t&&project(t.projectId)).map(t=>[t.projectId,t]));S.projects.filter(p=>tieList(p).some(t=>tieKey(t)===k)).forEach(p=>{if(!X.has(p.id))X.set(p.id,{projectId:p.id});});
    return [...X.values()].map(t=>{const p=project(t.projectId);return {p,air:p.airDate||tapeDateOf(p)||"",link:t.link||""};}).sort((a,b)=>(a.air||"9999").localeCompare(b.air||"9999")||String(a.p.name).localeCompare(String(b.p.name),"th"));};
  const inPeriod=(c,d)=>!d||((!c.start||d>=c.start)&&(!c.end||d<=c.end));
  const card=(c,i)=>{const k=tieKey(c.brand),T=tapes(k,c),inT=T.filter(t=>inPeriod(c,t.air)),aired=inT.filter(t=>t.air&&t.air<today).length,booked=inT.length-aired,slots=Math.max(0,Number(c.slots)||0),left=slots-inT.length;
    const pct=n=>slots?Math.min(100,n/Math.max(slots,inT.length)*100):0,lc=left<0?"over":left===0?"none":left<=Math.max(1,Math.round(slots*0.2))?"low":"";
    const per=c.start||c.end?(c.start?fmtD(c.start)+" "+(+c.start.slice(0,4)+543):"…")+" – "+(c.end?fmtD(c.end)+" "+(+c.end.slice(0,4)+543):"…"):"ไม่ได้กำหนดช่วงสัญญา";
    return '<div class="ti-card'+(left<0?" over":"")+'"><div class="ti-head"><h3>'+esc(c.brand)+'<small>'+per+'</small></h3><div class="ti-left '+lc+'"><b>'+(left<0?"เกิน "+(-left):left)+'</b><span>'+(left<0?"ชิ้นงาน":"ชิ้นงานที่เหลือ")+'</span></div></div>'+
      '<div class="ti-bar" title="ออกอากาศแล้ว '+aired+' · จองแล้ว '+booked+' · เหลือ '+Math.max(0,left)+'"><i class="aired" style="width:'+pct(aired)+'%"></i><i class="booked" style="width:'+pct(booked)+'%"></i></div>'+
      '<div class="ti-nums"><span>ซื้อไว้ <b>'+slots+'</b> ชิ้นงาน</span><span><i class="dot" style="background:#151821"></i>ออกอากาศแล้ว <b>'+aired+'</b></span><span><i class="dot" style="background:#F2C230"></i>จองเทปแล้ว <b>'+booked+'</b></span></div>'+
      (c.note?'<div class="ti-note">'+esc(c.note)+'</div>':"")+
      '<ul class="ti-list">'+(T.length?T.map(t=>'<li class="'+(inPeriod(c,t.air)?"":"out")+'"><span class="n" data-tip="'+esc(t.p.id)+'">'+esc(t.p.name)+'</span><span class="num">'+(t.air?(t.air<today?"ออกแล้ว ":"ออก ")+fmtD(t.air):"ยังไม่มีวันออกอากาศ")+(inPeriod(c,t.air)?"":" · นอกช่วงสัญญา")+'</span>'+(/^https?:\/\//.test(t.link)?'<a href="'+esc(t.link)+'" target="_blank" rel="noopener" style="font-size:12px;white-space:nowrap">ดูออกอากาศ ↗</a>':"")+'</li>').join(""):'<li><span class="none">ยังไม่มีเทปที่ใส่ Tie-in นี้</span></li>')+'</ul>'+
      '<div><button class="btn sm needs-write" data-tie="'+i+'">แก้ไขสัญญา</button></div></div>';};
  const loose=[...new Map(S.projects.flatMap(tieList).filter(t=>!seen.has(tieKey(t))).map(t=>[tieKey(t),t])).values()];
  const tot=C.reduce((a,c)=>a+Math.max(0,Number(c.slots)||0),0);
  return '<div class="sec-h"><h2>Tie-in ลูกค้า</h2><button class="btn sm primary needs-write" data-tie="new">+ เพิ่มสัญญา Tie-in</button><p>เช็กสล็อตของแต่ละแบรนด์ · นับจากเทปที่ใส่ชื่อแบรนด์ในช่อง Tie-in ของโปรเจกต์  · ถ้ากำหนดช่วงสัญญา จะนับเฉพาะเทปที่ออกอากาศในช่วงนั้น · เหลือ = ซื้อไว้ − (ออกอากาศแล้ว + จองเทปแล้ว)</p></div>'+
    (C.length?'<div class="kpis"><div class="kpi"><b>'+C.length+'</b><span>แบรนด์ที่มีสัญญา</span></div><div class="kpi"><b>'+tot+'</b><span>ชิ้นงานที่ซื้อรวม</span></div></div>':"")+
    (C.length?'<div class="ti-grid">'+C.map(card).join("")+'</div>':'<p class="empty" style="padding:18px 0">ยังไม่มีสัญญา Tie-in · กด "+ เพิ่มสัญญา Tie-in" แล้วใส่ชื่อแบรนด์กับจำนวนชิ้นงานที่ลูกค้าซื้อ</p>')+
    (loose.length?'<div class="sec-h" style="margin-top:22px"><h2 style="font-size:15px">แบรนด์ที่ยังไม่ได้ใส่จำนวนสล็อต</h2><p>มีในเทปแล้ว แต่ยังไม่มีสัญญา จึงยังคำนวณที่เหลือไม่ได้</p></div><div class="ti-grid">'+loose.map(b=>{const T=tapes(tieKey(b));return '<div class="ti-card"><div class="ti-head"><h3>'+esc(b)+'<small>'+T.length+' เทป</small></h3></div><ul class="ti-list">'+T.map(t=>'<li><span class="n" data-tip="'+esc(t.p.id)+'">'+esc(t.p.name)+'</span><span class="num">'+(t.air?fmtD(t.air):"—")+'</span></li>').join("")+'</ul><div><button class="btn sm needs-write" data-tie="new" data-tiebrand="'+esc(b)+'">+ ใส่จำนวนสล็อต</button></div></div>';}).join("")+'</div>':"");
}
function rsRel(d,today){const n=daysBetween(today,d);return n===0?"วันนี้":n===1?"พรุ่งนี้":n>0?"อีก "+n+" วัน":(-n)+" วันที่แล้ว";}
function rsResearch(){return S.queues.filter(q=>q.cat==="research"&&q.date).map(q=>({date:q.date,time:q.time||"",q}));}
function rsShoots(){const out=[];
  S.episodes.forEach(e=>{if(!e.shootDate)return;const p=project(e.projectId);if(!p)return;out.push({date:e.shootDate,p,ep:e});});
  S.projects.forEach(p=>{if(p.shootDate&&!S.episodes.some(e=>e.projectId===p.id&&e.shootDate===p.shootDate))out.push({date:p.shootDate,p,ep:null});});
  S.queues.forEach(q=>{if(q.cat==="shootx"&&q.date)out.push({date:q.date,time:q.time||"",q,x:true});});
  return out;}
function jcKey(c){return String(c||"").trim().toUpperCase();}
function jcRegistry(){const l=setting("jobcodes").list;return Array.isArray(l)?l.filter(x=>x&&x.code):[];}
/** Every Job Code: from the list kept on this tab, from projects, and from Research / extra-shoot queues. */
function jobCodes(){const M=new Map(),add=c=>{const k=jcKey(c);if(!k)return null;if(!M.has(k))M.set(k,{key:k,code:String(c).trim(),title:"",note:"",reg:-1,projects:[],items:[]});return M.get(k);};
  jcRegistry().forEach((r,i)=>{const g=add(r.code);if(!g)return;g.code=String(r.code).trim();g.title=r.title||"";g.note=r.note||"";g.reg=i;});
  S.projects.forEach(p=>{const g=add(p.code);if(g)g.projects.push(p);});
  rsShoots().forEach(r=>{const g=add(r.x?r.q.code:r.p.code);if(g)g.items.push({...r,kind:r.x?"shootx":"shoot"});});
  rsResearch().forEach(r=>{const g=add(r.q.code);if(g)g.items.push({...r,kind:"research"});});
  M.forEach(g=>g.items.sort((a,b)=>a.date.localeCompare(b.date)||String(a.time||"").localeCompare(String(b.time||""))));
  return [...M.values()];}
const JCK={research:"Research",shoot:"ถ่ายทำ",shootx:"ถ่ายทำเพิ่มเติม"};
function jcRow(r,today,showCode){const q=r.q,id=q?'data-rsq="'+esc(q.id)+'"'+(canWrite?' draggable="true" data-jcdrag="'+esc(q.id)+'"':""):r.ep?'data-rsep="'+esc(r.ep.id)+'"':'data-rsp="'+esc(r.p.id)+'"';
  const name=q?(q.title||"Research"):r.p.name+(r.ep?" · "+epName(r.ep):"");
  return '<button class="jc-row k-'+r.kind+(r.date<today?" past":"")+'" '+id+' title="'+(q&&canWrite?"ลากไปวางที่ Job Code อื่นได้":"คลิกเพื่อดูรายละเอียด")+'"><span class="num">'+fmtD(r.date)+(r.time?" "+esc(r.time):"")+'</span><span class="jc-k">'+JCK[r.kind]+'</span><span class="n">'+esc(name)+'</span>'+(showCode&&q&&q.code?'<span class="num" style="color:var(--muted)">'+esc(q.code)+'</span>':"")+'</button>';}
function vJC(today,tabs){
  const past=!!UI.rsPast,qq=String(UI.jcQ||"").trim().toLowerCase(),A=jobCodes(),nextOf=g=>(g.items.find(r=>r.date>=today)||{}).date||"";
  const G=A.filter(g=>qq?[g.code,g.title,g.note].concat(g.projects.map(p=>p.name),g.items.map(r=>r.q?r.q.title:"")).join(" ").toLowerCase().includes(qq):past||g.reg>=0||nextOf(g));
  G.sort((a,b)=>{const x=nextOf(a),y=nextOf(b);return (x?0:1)-(y?0:1)||x.localeCompare(y)||b.code.localeCompare(a.code,"th",{numeric:true});});
  const free=rsResearch().map(r=>({...r,kind:"research"})).concat(rsShoots().filter(r=>r.x).map(r=>({...r,kind:"shootx"}))).filter(r=>!jcKey(r.q.code)&&(past||r.date>=today)).sort((a,b)=>a.date.localeCompare(b.date)||String(a.time||"").localeCompare(String(b.time||"")));
  const linked=G.reduce((a,g)=>a+g.items.length,0);
  const card=g=>{const lab=g.title;
    return '<div class="jc-card" data-jcdrop="'+esc(g.key)+'"><div class="jc-h"><button class="jc-code" data-jcedit="'+esc(g.key)+'" title="แก้ชื่อหรือรายละเอียดของ Job Code">'+esc(g.code)+'</button><span class="num" style="color:var(--muted);font-size:12px;margin-left:auto">'+g.items.length+' คิว</span></div>'+
      (lab?'<div class="jc-t">'+esc(lab)+'</div>':"")+(g.projects.length?'<div class="rs-meta"><span>โปรเจกต์ '+g.projects.map(p=>'<button class="jc-p" data-rsp="'+esc(p.id)+'">'+esc(p.name)+'</button>').join(", ")+'</span></div>':"")+
      (g.note?'<div class="ti-note">'+esc(g.note)+'</div>':"")+
      '<div class="jc-list">'+(g.items.length?g.items.map(r=>jcRow(r,today)).join(""):'<p class="empty" style="padding:6px 0">ยังไม่มีคิว'+(canWrite?" · ลากคิวจากช่องขวามาวางที่นี่":"")+'</p>')+'</div></div>';};
  return '<div class="sec-h"><h2>Research &amp; Shooting</h2><button class="btn sm primary needs-write" data-jcedit="new">+ เพิ่ม Job Code</button><p>รวมคิวตาม Job Code · คิวถ่ายทำใช้ Job Code ของโปรเจกต์ · คิว Research และถ่ายทำเพิ่มเติมใส่ Job Code ได้ตอนเพิ่มคิวในปฏิทิน หรือลากคิวที่ยังไม่มี Job Code มาวางในการ์ด</p></div>'+tabs+
    '<div class="kpis"><div class="kpi"><b>'+A.length+'</b><span>Job Code ทั้งหมด</span></div><div class="kpi"><b>'+linked+'</b><span>คิวที่ผูก Job Code แล้ว</span></div><div class="kpi"><b>'+free.length+'</b><span>คิวที่ยังไม่มี Job Code'+(past?"":" (ที่จะถึง)")+'</span></div></div>'+
    '<div class="cal-bar" style="margin-top:14px;gap:8px;flex-wrap:wrap"><input id="jcQ" type="search" placeholder="ค้นหา Job Code / ชื่อเทป…" value="'+esc(UI.jcQ||"")+'" style="flex:1;min-width:180px;max-width:300px"><button class="btn sm'+(past?" on":"")+'" data-rspast>'+(past?"✓ ":"")+'แสดง Job Code และคิวที่ผ่านมาแล้ว</button><span style="font-size:12px;color:var(--muted)">'+(qq?"พบ "+G.length+" โค้ด":past?"แสดงทุกโค้ด":"แสดงเฉพาะโค้ดที่มีคิวจะถึง หรือที่เพิ่มในหน้านี้ ("+G.length+" จาก "+A.length+")")+'</span></div>'+
    '<div class="jc-wrap"><div class="jc-grid">'+(G.length?G.map(card).join(""):'<p class="empty" style="padding:14px 0">'+(qq?"ไม่พบ Job Code ที่ค้นหา":A.length?'ไม่มี Job Code ที่มีคิวจะถึง · กด "แสดง Job Code และคิวที่ผ่านมาแล้ว" เพื่อดูทั้งหมด':'ยังไม่มี Job Code · กด "+ เพิ่ม Job Code" หรือใส่ Job Code ในโปรเจกต์ / คิว')+'</p>')+'</div>'+
    '<aside class="panel jc-free" data-jcdrop=""><h3 style="margin:0;font-size:14px">คิวที่ยังไม่มี Job Code</h3><p style="margin:0;font-size:12px;color:var(--muted)">Research และถ่ายทำเพิ่มเติม'+(canWrite?' · ลากไปวางในการ์ด Job Code · ลากคิวจากการ์ดมาวางที่นี่เพื่อเอา Job Code ออก':"")+'</p>'+
    (free.length?free.map(r=>jcRow(r,today)).join(""):'<p class="empty">ทุกคิวมี Job Code แล้ว</p>')+'</aside></div>';
}
function vRS(){
  const today=todayISO(),SH=UI.rsKind==="shoot",past=!!UI.rsPast;
  const tabs='<div class="qtabs" role="tablist" style="margin-bottom:14px"><button role="tab" data-rskind="research" aria-selected="'+(UI.rsKind!=="shoot"&&UI.rsKind!=="code")+'">Research</button><button role="tab" data-rskind="shoot" aria-selected="'+SH+'">Shooting</button><button role="tab" data-rskind="code" aria-selected="'+(UI.rsKind==="code")+'">Job Code</button></div>';
  if(UI.rsKind==="code")return vJC(today,tabs);
  const all=SH?rsShoots():rsResearch(),L=all.filter(r=>past||r.date>=today).sort((a,b)=>a.date.localeCompare(b.date)||String(a.time||"").localeCompare(String(b.time||""))||String(a.p?a.p.name:a.q.title).localeCompare(String(b.p?b.p.name:b.q.title),"th"));
  const up=all.filter(r=>r.date>=today),wk=up.filter(r=>daysBetween(today,r.date)<=7).length,nxt=up.slice().sort((a,b)=>a.date.localeCompare(b.date))[0];
  const names=(p,tk)=>crewOf(p,tk).map(x=>(member(x.id)||{}).name).filter(Boolean).join(", ");
  const item=r=>{if(!SH||r.x){const q=r.q;return '<button class="rs-it'+(r.x?" shoot":"")+'" data-rsq="'+esc(q.id)+'"><h4>'+esc(q.title||"Research")+(r.x?' <span class="rs-rel">ถ่ายทำเพิ่มเติม</span>':"")+(q.code?'<span class="rs-rel">Job Code <b style="font-family:var(--mono);color:var(--ink)">'+esc(q.code)+'</b></span>':"")+'</h4><div class="rs-meta">'+(q.time?'<span>เวลา <b>'+esc(q.time)+'</b></span>':"")+(q.place?'<span>สถานที่ <b>'+esc(q.place)+'</b></span>':"")+(q.mode?'<span>รูปแบบ <b>'+(q.mode==="online"?"Online":"On site")+'</b></span>':"")+((Array.isArray(q.who)&&q.who.length)?'<span>Creative <b>'+esc(q.who.map(id=>(member(id)||{}).name).filter(Boolean).join(", "))+'</b></span>':"")+(!q.time&&!q.place&&!q.mode?'<span>ยังไม่ระบุเวลา / สถานที่</span>':"")+'</div>'+(q.note?'<div class="rs-note">'+esc(q.note)+'</div>':"")+'</button>';}
    const p=r.p,cr=[["Producer","Producer"],["Creative","Creative"],["Content Creator","Content"],["Production Support & Co-ordinator","Support"]].map(([tk,l])=>{const n=names(p,tk);return n?'<span>'+l+' <b>'+esc(n)+'</b></span>':"";}).join("");
    return '<button class="rs-it shoot" '+(r.ep?'data-rsep="'+esc(r.ep.id)+'"':'data-rsp="'+esc(p.id)+'"')+'><h4>'+esc(p.name)+(r.ep?' · '+esc(epName(r.ep)):"")+' '+tapeBadge((r.ep&&r.ep.tapeType)||p.tapeType||"normal")+(p.code?'<span class="rs-rel">Job Code <b style="font-family:var(--mono);color:var(--ink)">'+esc(p.code)+'</b></span>':"")+tieBadges(p)+'</h4><div class="rs-meta">'+
      '<span>สถานะ <b>'+esc(p.status||"—")+'</b></span>'+(p.airDate?'<span>ออกอากาศ <b>'+fmtD(p.airDate)+'</b></span>':"")+cr+'</div>'+
      ((r.ep&&r.ep.note)||p.note?'<div class="rs-note">'+esc((r.ep&&r.ep.note)||p.note)+'</div>':"")+'</button>';};
  const G={};L.forEach(r=>{(G[r.date]=G[r.date]||[]).push(r);});
  const days=Object.keys(G).map(dt=>{const d=new Date(dt+"T00:00:00");return '<div class="rs-day'+(dt<today?" past":"")+'"><div class="d'+(dt===today?" today":"")+'"><b>'+d.getDate()+'</b><small>'+TH_WD[d.getDay()]+' '+TH_M[d.getMonth()]+' '+(d.getFullYear()+543)+'</small><small><span class="rs-rel">'+rsRel(dt,today)+'</span></small></div><div class="rs-items">'+G[dt].map(item).join("")+'</div></div>';}).join("");
  return '<div class="sec-h"><h2>Research &amp; Shooting</h2>'+(SH?"":'<button class="btn sm primary needs-write" data-rsadd>+ เพิ่มคิว Research</button>')+'<p>'+(SH?'สรุปคิวถ่ายทำทั้งหมด เรียงตามวันถ่าย · ดึงจากวันถ่ายทำของโปรเจกต์และเทป · คลิกเพื่อดูหรือแก้รายละเอียด':'สรุปคิว Research ทั้งหมด เรียงตามวันและเวลา · ดึงจากคิว Research ในปฏิทิน · คลิกเพื่อดูหรือแก้รายละเอียด')+'</p></div>'+
    tabs+
    '<div class="kpis"><div class="kpi"><b>'+up.length+'</b><span>'+(SH?"คิวถ่ายทำที่จะถึง":"คิว Research ที่จะถึง")+'</span></div><div class="kpi"><b>'+wk+'</b><span>ภายใน 7 วัน</span></div><div class="kpi"><b class="num" style="font-size:20px">'+(nxt?fmtD(nxt.date):"—")+'</b><span>'+(nxt?"คิวถัดไป · "+rsRel(nxt.date,today):"ยังไม่มีคิวถัดไป")+'</span></div></div>'+
    '<div class="cal-bar" style="margin-top:14px"><button class="btn sm'+(past?" on":"")+'" data-rspast>'+(past?"✓ ":"")+'แสดงคิวที่ผ่านมาแล้ว</button></div>'+
    '<div class="panel" style="margin-top:12px">'+(days||'<p class="empty" style="padding:14px 0">'+(SH?"ยังไม่มีคิวถ่ายทำ"+(past?"":"ที่จะถึง")+" · ใส่วันถ่ายทำได้ที่หน้าโปรเจกต์ หรือกดช่องวันในปฏิทิน":"ยังไม่มีคิว Research"+(past?"":"ที่จะถึง")+" · กด \"+ เพิ่มคิว Research\" หรือกดช่องวันในปฏิทิน")+'</p>')+'</div>';
}
function vTeam(){
  return '<div class="sec-h"><h2>ทีม</h2><button class="btn primary needs-write" data-newmember>+ เพิ่มสมาชิก</button><p>Workload นับงานที่ยังไม่เสร็จ: ว่าง 0–2 · ปกติ 3–5 · หนัก 6 ขึ้นไป ใช้ดูตอนแจกงาน · คลิกชื่อเพื่อดูงานของคนนั้น</p></div><div class="tgroups">'+
  TEAMS.map(tm=>{
    const M=S.members.filter(m=>m.team===tm.key).map(m=>{const L=ALLT().filter(t=>t.assigneeId===m.id);return {m,open:L.filter(isOpen).length,od:L.filter(t=>alertOf(t)==="overdue").length};}).sort((a,b)=>b.open-a.open);
    return '<div class="tg" style="--tc:'+tm.c+'"><div class="tg-h"><h3>'+esc(tm.label)+'</h3><span class="num" style="color:var(--muted);font-size:12px">'+M.length+' คน</span><button class="btn sm needs-write" data-newmember="'+esc(tm.key)+'">+ เพิ่ม</button></div>'+
      (M.length?M.map(x=>{const w=workload(x.open);return '<div class="mem" data-member="'+esc(x.m.id)+'" tabindex="0"><span class="av">'+initials(x.m.name)+'</span><div><b>'+esc(x.m.name)+'</b><small>'+esc(x.m.role||"")+(x.m.contact?" · "+esc(x.m.contact):"")+'</small></div><div class="load"><span class="lv '+w[0]+'">'+w[1]+'</span><span class="num" style="color:var(--muted)">'+x.open+' งาน'+(x.od?' · <span style="color:var(--danger)">เลย '+x.od+'</span>':"")+'</span><button class="btn sm needs-write" data-editmember="'+esc(x.m.id)+'">แก้ไข</button></div></div>';}).join(""):'<p class="empty" style="padding:12px 16px">ยังไม่มีสมาชิก</p>')+'</div>';
  }).join("")+'</div>';
}
const GW=30,GOFF=8,LH=42;
const PHS={"ph-cut":["ตัด","ตัด"],"ph-spot":["SPOT","SP"],"ph-del":["Teaser","TS"],"ph-cl":["ลูกค้า","ลค."],"ph-sub":["Sub","Sub"],"ph-onl":["Online","ONL"],"ph-cm":["แก้","แก้"],"ph-cm2":["แก้","แก้"]};
function qtabHead(nTodo){const nDone=scheduledProjects().length;
  return '<div class="qtabs" role="tablist"><button role="tab" data-qtab="todo" aria-selected="'+(UI.qtab!=="done")+'">ยังไม่ได้วางคิว <span class="num">'+(UI.qtab==="done"?nTodo:nTodo)+'</span></button><button role="tab" data-qtab="done" aria-selected="'+(UI.qtab==="done")+'">วางคิวแล้ว <span class="num">'+nDone+'</span></button><span class="none" style="margin-left:auto;font-size:12px">เรียงตามวันออกอากาศ</span></div>';}
function doneQueueList(nTodo){
  const L=scheduledProjects(),today=todayISO();
  return '<div class="panel">'+qtabHead(nTodo)+(L.length?'<div class="rows">'+L.map(p=>{const o=orderOf(p.id),e=o.editor||{},b=edBar(o),m=member(e.assignee),td=p.airDate?tapeDue(p.airDate,p.tapeDate):null;
    const st=ED_KEYS.filter(k=>(e[k]||{}).start&&(e[k]||{}).s!=="na");const dn=st.filter(k=>(e[k]||{}).s==="done").length;
    const lateTape=td&&b.d>td.thu;const started=(e.full||{}).s&&(e.full||{}).s!=="todo";
    return '<div class="row" style="cursor:default"><span class="num" style="white-space:nowrap;min-width:150px">'+(p.airDate?"ออกอากาศ "+fmtD(p.airDate):"ไม่มีวันออกอากาศ")+'</span><div class="t"><div>'+esc(p.name)+' '+tapeBadge(p.tapeType||"normal")+' '+supBadge(p)+'</div>'+
      '<small style="white-space:normal">'+esc(m?m.name:"ยังไม่ระบุ Editor")+' · คิว <span class="num">'+fmtD(b.s)+' – '+fmtD(b.d)+'</span>'+(td?' · ส่งเทป <span class="num">'+fmtD(td.wed)+'</span>':"")+' · เสร็จ '+dn+'/'+st.length+' ขั้น'+(e.autoPlan?' · คำนวณอัตโนมัติ':' · จัดเอง')+(lateTape?' · <b style="color:var(--danger)">เลยวันส่งเทป</b>':"")+'</small></div>'+
      '<span style="display:flex;gap:6px;flex-wrap:wrap;justify-content:flex-end"><button class="btn sm" data-order="'+esc(p.id)+'" data-osec="editor">แก้คิวในใบงาน</button><button class="btn sm danger needs-write" data-clearq="'+esc(p.id)+'"'+(started?' title="เริ่มตัดแล้ว"':"")+'>ล้างคิว</button></span></div>';}).join("")+'</div>':'<p class="empty">ยังไม่มีเทปที่วางคิว</p>')+'</div>';}
function vEditorQ(){
  if(!UI.gStart){UI.gStart=isoAdd(todayISO(),-7);}
  const DAYS=63,start=UI.gStart,H=holSet(),hmap={};holidayList().forEach(h=>hmap[h.date]=h.name);
  const days=[];for(let i=0;i<DAYS;i++)days.push(isoAdd(start,i));const end=days[DAYS-1],today=todayISO();
  const idx=iso=>daysBetween(start,iso);const CMP=UI.gCompact!==false,Wd=days.map(d=>CMP&&!isWork(d,H)?GOFF:GW),X=[0];Wd.forEach((w,i)=>X.push(X[i]+w));UI.gX=X;const TOT=X[DAYS];
  // header
  let mh="",cur=-1,span=0,lab="";days.forEach((d,i)=>{const m=new Date(d+"T00:00:00");if(m.getMonth()!==cur){if(span)mh+='<div class="gm" style="width:'+span+'px">'+lab+'</div>';cur=m.getMonth();span=0;lab=TH_MF[cur]+" "+(m.getFullYear()+543);}span+=Wd[i];});mh+='<div class="gm" style="width:'+span+'px">'+lab+'</div>';
  const dh=days.map((d,i)=>{const dt=new Date(d+"T00:00:00"),w=!isWork(d,H),nar=Wd[i]<GW;return '<div class="gd'+(w?" off":"")+(nar?" nar":"")+(dt.getDay()===1?" wk":"")+(d===today?" now":"")+'" style="width:'+Wd[i]+'px" title="'+esc(fmtD(d)+(hmap[d]?" · "+hmap[d]:w?" · วันหยุด":""))+'">'+(nar?"":'<small>'+TH_WD[dt.getDay()].replace(".","")+'</small><b>'+dt.getDate()+'</b>')+'</div>';}).join("");
  // rows
  const eds=S.members.filter(m=>m.team==="Editor").sort((a,b)=>String(a.name).localeCompare(String(b.name),"th"));
  const bars=editorBars().concat(S.edjobs.filter(j=>j.start&&j.due).map(j=>({job:j,s:j.start,d:j.due<j.start?j.start:j.due,as:j.editorId||""})));const rowsDef=eds.map(m=>({id:m.id,name:m.name})).concat(bars.some(b=>!b.as||!eds.some(m=>m.id===b.as))?[{id:"",name:"ยังไม่ระบุ Editor"}]:[]);
  const rowHtml=rowsDef.map(r=>{
    const B=bars.filter(b=>r.id?b.as===r.id:(!b.as||!eds.some(m=>m.id===b.as))).sort((a,b)=>a.s.localeCompare(b.s));
    const lanes=[];B.forEach(b=>{let l=lanes.findIndex(e=>e<b.s);if(l<0){l=lanes.length;lanes.push(b.d);}else lanes[l]=b.d;b.lane=l;});
    const nL=Math.max(1,lanes.length);
    const load={};B.forEach(b=>{let d=b.s,i=0;while(d<=b.d&&i++<400){if(isWork(d,H))load[d]=(load[d]||0)+1;d=isoAdd(d,1);}});
    const cells=days.map((d,i)=>'<div class="gc'+(!isWork(d,H)?" off":"")+(Wd[i]<GW?" nar":"")+(new Date(d+"T00:00:00").getDay()===1?" wk":"")+(load[d]>=3?" l3":load[d]>=2?" l2":"")+(d===today?" now":"")+'" style="width:'+Wd[i]+'px"></div>').join("");
    const maxLoad=Math.max(0,...Object.keys(load).filter(d=>d>=start&&d<=end).map(d=>load[d]));
    const holes=(L,R)=>{let h="",i=L;while(i<=R){if(!isWork(days[i],H)){let j=i;while(j+1<=R&&!isWork(days[j+1],H))j++;h+='<b class="ghole" style="left:'+(X[i]-X[L]-1)+'px;width:'+(X[j+1]-X[i]+2)+'px" title="วันหยุด · ไม่มีคิวทำงาน"></b>';i=j+1;}else i++;}return h;};
    const lblSt=(L,R,R2)=>{if(CMP){let a=L;while(a<R&&!isWork(days[a],H))a++;const z=Math.max(a,Math.min(R,R2==null?R:R2));return ' style="position:absolute;top:0;left:'+(X[a]-X[L])+'px;max-width:'+(X[z+1]-X[a])+'px"';}const runs=[];let i=L;while(i<=R){if(isWork(days[i],H)){let j=i;while(j+1<=R&&isWork(days[j+1],H))j++;runs.push([i,j]);i=j+1;}else i++;}if(!runs.length)return "";const best=runs.find(x=>x[1]-x[0]>=2)||runs.reduce((m,x)=>x[1]-x[0]>m[1]-m[0]?x:m,runs[0]);return ' style="position:absolute;top:0;left:'+(X[best[0]]-X[L])+'px;max-width:'+(X[best[1]+1]-X[best[0]])+'px"';};
    const bh=B.map(b=>{if(b.d<start||b.s>end)return "";
      if(b.job){const L=Math.max(0,idx(b.s)),R=Math.min(DAYS-1,idx(b.d)),dn=(b.job.s||"todo")==="done";return '<div class="gbar job'+(dn?" done":"")+'" data-gj="'+esc(b.job.id)+'" data-gs="'+b.s+'" style="left:'+X[L]+'px;width:'+(X[R+1]-X[L])+'px;top:'+(b.lane*LH+5)+'px" title="'+esc("งานตัดพิเศษ: "+(b.job.title||"")+" · "+fmtD(b.s)+" – "+fmtD(b.d))+'"><span class="gl"'+lblSt(L,R)+'>★ '+esc(b.job.title||"งานตัดพิเศษ")+'</span>'+holes(L,R)+'</div>';}
      const e=b.o.editor||{},client=(b.p.tapeType||"normal")==="client";
      const L=Math.max(0,idx(b.s)),R=Math.min(DAYS-1,idx(b.d));
      if(b.part){const P0=SPLIT[b.part],tdo=b.p.airDate?tapeDue(b.p.airDate,b.p.tapeDate):null,lt=tdo&&b.d>tdo.thu&&((e[b.part]||{}).s||"todo")!=="done";const mn=member(e.assignee);
        return '<div class="gbar gonl'+(b.part==="subtitle"?" gsub":"")+(lt?" late":"")+'" data-gp="'+esc(b.p.id)+'" data-gpart="'+b.part+'" data-gs="'+b.s+'" style="left:'+X[L]+'px;width:'+(X[R+1]-X[L])+'px;top:'+(b.lane*LH+5)+'px" title="'+esc(P0.l+" · "+b.p.name+" · "+fmtD(b.s)+" – "+fmtD(b.d)+(mn?" · คนตัดหลัก "+mn.name:"")+" · คลิกเพื่อเปลี่ยนคนทำ")+'"><i class="'+P0.ph+'" style="left:0;width:100%"></i><span class="gl"'+lblSt(L,R)+'>'+P0.sh+' · '+esc(b.p.name)+'</span>'+holes(L,R)+'</div>';}
      const SG=[];const seg=(s,d,cls,t)=>{if(s&&d&&d>=s)SG.push({s,d,cls,t});return "";};
      const segR=(s,d,cls,t)=>{if(!s||!d||d<s)return "";const a=Math.max(idx(s),L),z=Math.min(idx(d),R);if(z<a)return "";const sw=X[z+1]-X[a],pk=PHS[cls.split(" ")[0]],sl=pk&&(sw>=46?pk[0]:pk[1]);return '<i class="'+cls+'" style="left:'+(X[a]-X[L])+'px;width:'+sw+'px" title="'+esc(t+" · "+fmtD(s)+" – "+fmtD(d))+'">'+(sl&&sw>=28?'<em>'+sl+'</em>':"")+'</i>';};
      let segs="";const PH={full:["ph-cut","ตัด Full VDO"],spot:["ph-spot","SPOT"],teaser:["ph-del","Teaser"],cmCP:["ph-cm","ส่งตรวจ C&P"],cmPer:["ph-cm2","ส่งตรวจพี่เปอร์"],cmClient:["ph-cl","แก้ Comment ลูกค้า"],subtitle:["ph-sub","ใส่ Subtitle"],online:["ph-onl","ชิ้นงาน Online"]};
      const MK=[];ED_KEYS.forEach(k=>{const v=e[k]||{};if(v.s==="na"||(SPLIT[k]&&partAs(b.o,k)))return;if((k==="cmCP"||k==="cmPer")&&!v.start){if(v.due)MK.push([v.due,k]);return;}if(k==="full"){const fe=fullEnd(e,b.p);if(!edNew(e)){segs+=seg(v.start,fe,PH.full[0],PH.full[1]);return;}const c=(e.cmCP||{}).due,pp=(e.cmPer||{}).due;const ce=c&&c<fe?c:fe;segs+=seg(v.start,ce,PH.full[0],PH.full[1]);
          if(c&&c<fe){const pe=pp&&pp>c&&pp<fe?pp:fe;segs+=seg(isoAdd(c,1),pe,"ph-cm","แก้งานหลังส่งตรวจ C&P");if(pp&&pp>c&&pp<fe)segs+=seg(isoAdd(pp,1),fe,"ph-cm2","แก้งานหลังส่งตรวจพี่เปอร์");}return;}segs+=seg(v.start,v.due||v.start,PH[k][0],PH[k][1]);});
      SG.sort((x,y)=>x.s.localeCompare(y.s));let mxE="";SG.forEach((g2,i)=>{const nx=SG[i+1];const inside=mxE&&g2.d<mxE;const fill=g2.d;segs+=segR(g2.s,fill,g2.cls+(inside?" gin":""),g2.t);if(g2.d>mxE)mxE=g2.d;});
      const tdd=b.p.airDate?tapeDue(b.p.airDate,b.p.tapeDate):null;
      const dmk=tdd&&tdd.wed>=start&&tdd.wed<=end?'<span class="gdue" style="left:'+(X[idx(tdd.wed)]+Wd[idx(tdd.wed)]/2-6)+'px;top:'+(b.lane*LH)+'px" title="'+(tdd.fixed?'ส่งเทป '+fmtD(tdd.wed):'ส่งเทป พุธ '+fmtD(tdd.wed)+' (ช้าสุดพฤหัส '+fmtD(tdd.thu)+')')+' · '+esc(b.p.name)+'"></span>':"";
      const air=b.p.airDate&&b.p.airDate>=start&&b.p.airDate<=end?'<span class="gair" style="left:'+(X[idx(b.p.airDate)]+Wd[idx(b.p.airDate)]/2-6)+'px;top:'+(b.lane*LH+8)+'px" title="ออกอากาศ '+fmtD(b.p.airDate)+' · '+esc(b.p.name)+'"></span>':"";
      const spLate=b.p.airDate&&(((e.spot||{}).due&&e.spot.due>spotTarget(b.p.airDate,b.p.spotDate)&&(e.spot.s||"todo")!=="done")||((e.teaser||{}).due&&e.teaser.due>teaserTarget(b.p.airDate)&&(e.teaser.s||"todo")!=="done"));
      const ecb=earliestCut(b.p.shootDate);const preShoot=ecb&&b.s<ecb;
      const late=(tdd&&b.d>tdd.thu)||spLate||preShoot;const rkb=tapeRisk(b.p);
      return '<div class="gbar'+(client?" cl":"")+(late?" late":"")+'" data-gp="'+esc(b.p.id)+'" data-gs="'+b.s+'" style="left:'+X[L]+'px;width:'+(X[R+1]-X[L])+'px;top:'+(b.lane*LH+5)+'px" title="'+esc(b.p.name+" · "+fmtD(b.s)+" – "+fmtD(b.d))+'">'+segs+'<span class="gl"'+lblSt(L,R,(cutEnd=>cutEnd?Math.min(R,idx(cutEnd)):R)(SG.filter(g=>/^ph-(cut|cm)/.test(g.cls)).reduce((m,g)=>g.d>m?g.d:m,"")))+'>'+(rkb?"⚠ ":"")+esc(b.p.name)+'</span>'+holes(L,R)+MK.map(([d,k])=>{const i=idx(d);if(i<L||i>R)return "";return '<s class="gms" style="left:'+(X[i+1]-X[L]-4)+'px" title="'+esc((k==="cmCP"?"ส่งตรวจ C&P ":"ส่งตรวจพี่เปอร์ ")+fmtD(d)+((e[k]||{}).s==="done"?" · ส่งแล้ว":""))+'"><em>'+(k==="cmCP"?"C":"P")+'</em></s>';}).join("")+'</div>'+dmk;}).join("");
    let gh="";if(r.id){const busy=new Set();B.forEach(b=>{let d=b.s,i=0;while(d<=b.d&&i++<400){busy.add(d);d=isoAdd(d,1);}});
      const lastBusy=B.reduce((m,b)=>b.d>m?b.d:m,"");const from=today>start?today:start;const runs=[];let cur=null,d=from,i=0;
      while(d<=end&&i++<200){if(isWork(d,H)){if(!busy.has(d)){if(!cur){cur={s:d,e:d,n:0};runs.push(cur);}cur.e=d;cur.n++;}else cur=null;}d=isoAdd(d,1);}
      runs.forEach(g=>{const inner=lastBusy&&g.e<lastBusy;const stop=inner?g.e:days[Math.min(DAYS-1,idx(g.s)+9)];
        const pcs=[];let p=null,dd=g.s,k=0,wd=0;while(dd<=stop&&k++<80){if(isWork(dd,H)&&(inner||wd<3)){if(!p){p={a:dd,b:dd};pcs.push(p);}p.b=dd;wd++;}else p=null;dd=isoAdd(dd,1);}
        const tt=esc(r.name+(inner?" ว่าง "+g.n+" วันทำงาน ("+fmtD(g.s)+" – "+fmtD(g.e)+") ไม่นับเสาร์-อาทิตย์/วันหยุด":" ว่างตั้งแต่ "+fmtD(g.s))+" · คลิกเพื่อเติมงาน");
        const wi=pcs.reduce((m,q,i)=>idx(q.b)-idx(q.a)>idx(pcs[m].b)-idx(pcs[m].a)?i:m,0);
        pcs.forEach((q,qi)=>{const L=idx(q.a),R=idx(q.b);if(L<0||L>=DAYS)return;const w=Math.min(R,DAYS-1)-L+1;
          const lab=qi!==wi?"+":inner?(w>=3?"ว่าง "+g.n+" วัน +":w>=2?"ว่าง "+g.n:String(g.n)):(w>=3?"ว่างตั้งแต่ "+fmtD(g.s):"ว่าง");
          gh+='<button type="button" class="ggap'+(inner?"":" open")+' needs-write" data-gap="'+esc(r.id)+'" data-gs="'+g.s+'" data-ge="'+(inner?g.e:"")+'" data-gn="'+(inner?g.n:"")+'" style="left:'+(X[L]+2)+'px;width:'+(X[Math.min(R,DAYS-1)+1]-X[L]-4)+'px" title="'+tt+'">'+lab+'</button>';});});}
    const cnt=B.filter(b=>!b.job&&!b.part&&!(b.d<today)).length,on=B.filter(b=>b.part==="online"&&!(b.d<today)).length,sb=B.filter(b=>b.part==="subtitle"&&!(b.d<today)).length,jc=B.filter(b=>b.job&&!(b.d<today)).length;
    return '<div class="grow" data-row="'+esc(r.id)+'"><div class="gname"><b>'+esc(r.name)+'</b><small>'+cnt+' เทป'+(sb?' + Sub '+sb:"")+(on?' + Online '+on:"")+(jc?' + งานพิเศษ '+jc:"")+' ในคิว'+(maxLoad>=2?' · <span class="'+(maxLoad>=3?"bad":"warn")+'">ซ้อน '+maxLoad+' เทป</span>':"")+'</small></div><div class="glane" style="height:'+(nL*LH+8)+'px;width:'+TOT+'px">'+cells+gh+bh+'</div></div>';}).join("");
  // unscheduled
  const unsched=S.projects.filter(p=>p.status!=="ส่งงานแล้ว"&&!edBar(orderOf(p.id)||{})).sort((a,b)=>(a.airDate||"9999").localeCompare(b.airDate||"9999")||String(a.name).localeCompare(String(b.name),"th"));
  const startBy=p=>p.airDate?planBack(p.airDate,(p.tapeType||"normal")==="client",p.shootDate,false,p.tapeDate,consOf(p),todayISO()):null;
  const T=tpl();
  return '<div class="sec-h"><h2>คิว Editor</h2><button class="btn sm primary needs-write" data-newjob>+ งานตัดพิเศษ</button><button class="btn sm" data-hol>วันหยุด ('+holidayList().filter(h=>h.date>=today).length+')</button><p>1 แถว = 1 Editor · แถบ = 1 เทป · ลากแถบซ้าย-ขวาเพื่อเลื่อนคิว ลากขึ้น-ลงเพื่อย้ายไปให้ Editor อีกคน · คลิกแถบเพื่อเปิดใบงาน · แถบสีเทาเข้ม ★ = งานตัดพิเศษ · ▼ = วันส่งเทป (พุธ ช้าสุดพฤหัส)</p></div>'+
    ((R=>R.length?'<div class="panel risk-panel"><h3>⚠ เทปที่เวลาตัดน้อย / เสี่ยงส่งไม่ทัน ('+R.length+')</h3><div class="rows">'+R.map(([p,r])=>'<div class="row" style="cursor:default"><span class="num" style="white-space:nowrap;min-width:150px">ออกอากาศ '+fmtD(p.airDate)+'</span><div class="t"><div>'+esc(p.name)+' '+tapeBadge(p.tapeType||"normal")+'</div><small class="'+(r.lvl==="late"?"bad":"warn")+'" style="white-space:normal">'+esc(riskText(r))+'</small></div><button class="btn sm" data-order="'+esc(p.id)+'" data-osec="editor">เปิดใบงาน</button></div>').join("")+'</div></div>':"")(S.projects.map(p=>[p,tapeRisk(p)]).filter(x=>x[1]).sort((a,b)=>a[0].airDate.localeCompare(b[0].airDate))))+
    (UI.qtab!=="done"?(unsched.length?'<div class="panel">'+qtabHead(unsched.length)+'<div class="rows">'+unsched.map(p=>'<div class="row" style="cursor:default"><span class="num" style="white-space:nowrap;min-width:150px">'+(p.airDate?"ออกอากาศ "+fmtD(p.airDate):"ไม่มีวันออกอากาศ")+'</span><div class="t"><div>'+esc(p.name)+' '+tapeBadge(p.tapeType||"normal")+' '+supBadge(p)+'</div>'+((pl=>{if(!pl)return "";const sb=pl.start;
      if(pl.squeeze)return '<small class="'+(pl.short?"bad":"warn")+'">'+(pl.floorBy==="shoot"?"ถ่ายทำ "+fmtD(pl.shoot)+" → ":"")+'เริ่มตัดได้ '+fmtD(pl.start)+' (สูตรปกติ '+fmtD(pl.ideal)+') · '+(pl.short?'บีบเต็มที่ยังขาด '+pl.short+' วัน':'บีบเวลาให้: '+esc(pl.compressed.join(", ")))+'</small>';
      return '<small class="'+(sb<today?"bad":daysBetween(today,sb)<=3?"warn":"")+'">'+(sb<today?"ต้องเริ่มตัดตั้งแต่ "+fmtD(sb)+" (เลยมาแล้ว)":"ต้องเริ่มตัดภายใน "+fmtD(sb)+(sb===today?" (วันนี้)":" (อีก "+daysBetween(today,sb)+" วัน)"))+(p.shootDate?' · ถ่ายทำ '+fmtD(p.shootDate):"")+'</small>';})(startBy(p)))+'</div><button class="btn sm primary needs-write" data-order="'+esc(p.id)+'" data-osec="editor">วางคิวในใบงาน</button></div>').join("")+'</div></div>':'<div class="panel">'+qtabHead(0)+'<p class="empty">ทุกเทปวางคิวแล้ว</p></div>'):doneQueueList(unsched.length))+
    '<div class="cal-bar"><button class="btn sm" data-gnav="-28" aria-label="ย้อน 4 สัปดาห์">‹</button><button class="btn sm" data-gnav="0">วันนี้</button><button class="btn sm" data-gnav="28" aria-label="ถัดไป 4 สัปดาห์">›</button><button class="btn sm'+(CMP?" on":"")+'" data-gcompact aria-pressed="'+CMP+'" title="ย่อคอลัมน์เสาร์-อาทิตย์และวันหยุดให้แคบลง">'+(CMP?"✓ ":"")+'ย่อวันหยุด</button><span style="flex:1"></span>'+
    '<details class="gkey"'+(UI.gKey?" open":"")+'><summary>คำอธิบายสี</summary><div class="calkey"><span><i style="background:var(--t-editor)"></i>ตัด Full VDO</span><span><i style="background:color-mix(in srgb,var(--t-editor) 55%,var(--surface))"></i>แก้งานหลังส่งตรวจ</span><span><i style="background:#FDE047;width:4px"></i>วันส่งตรวจ C&amp;P (C) / พี่เปอร์ (P)</span><span><i style="background:var(--danger)"></i>Comment ลูกค้า</span><span><i style="background:#64748B"></i>Subtitle</span><span><i style="background:#7C3AED"></i>SPOT</span><span><i style="background:#0E8F9B"></i>Teaser</span><span><i style="background:#2563EB"></i>Online</span><span><i style="width:0;height:0;border-left:6px solid transparent;border-right:6px solid transparent;border-top:9px solid var(--ink);border-radius:0;background:none"></i>ส่งเทป (พุธ)</span><span><i style="background:color-mix(in srgb,var(--danger) 22%,transparent);border:1px solid var(--danger)"></i>เสาร์-อาทิตย์ / วันหยุด</span><span><i style="background:#FEF3C7;border:1px solid #F59E0B"></i>ซ้อน 2 เทป</span><span><i style="background:var(--danger-bg);border:1px solid var(--danger)"></i>ซ้อน 3+</span></div></details></div>'+
    (rowsDef.length?'<div class="gwrap" data-keep="gantt"><div class="ghead"><div class="gname gh"></div><div><div class="gmrow">'+mh+'</div><div class="gdrow">'+dh+'</div></div></div>'+rowHtml+'</div>':'<div class="panel"><p class="empty">ยังไม่มีสมาชิกทีม Editor เพิ่มได้ที่แท็บ "ทีม"</p></div>');
}
const imgUrl=im=>/^https:\/\//.test((im&&im.url)||"")?im.url:"";
function imgSrc(im){const u=imgUrl(im);return u&&store.media(u)||u;}
function briefBox(o){const a=oget(o,"creative","activity");if(a.has!=="yes")return "";
  return '<div class="brief"><b>บรีฟกิจกรรมท้ายรายการ (จาก Creative)</b>'+(a.brief?'<p>'+esc(a.brief).replace(/\n/g,"<br>")+'</p>':'<p class="none">ยังไม่มีรายละเอียด</p>')+((a.images||[]).length?'<div class="thumbs">'+a.images.map(im=>'<a href="'+esc(imgUrl(im))+'" target="_blank" rel="noopener"><img src="'+esc(imgSrc(im))+'" alt="รูปประกอบบรีฟ"></a>').join("")+'</div>':"")+'</div>';}
function orderGrid(p){
  const o=orderOf(p.id);
  if(!o)return '<div class="ogrid-empty"><span class="none">ยังไม่ได้กรอกใบงาน กด "กรอกใบงาน" ด้านบนเพื่อเริ่ม</span></div>';
  return '<div class="ogrid">'+ORDER.map(g=>{const tm=team(g.team),sd=o[g.sec]||{},m=member(sd.assignee);
    return '<div class="ocol" style="--tc:'+tm.c+'" data-order="'+esc(p.id)+'" data-osec="'+g.sec+'"><div class="ocol-h"><b>'+esc(tm.label)+'</b><small>'+esc(m?m.name:"ยังไม่มีผู้รับผิดชอบ")+'</small></div>'+
      g.items.map(it=>{const v=sd[it.k]||{};
        if(it.activity)return '<div class="oli"><span class="odot '+(v.has==="yes"?"doing":"na")+'"></span><span>'+it.l+': <b>'+(v.has==="yes"?"มี":"ไม่มี")+'</b></span></div>';
        const s=v.s||"todo",due=v.due||v.date,vt={status:s==="na"?"done":s,deadline:due};
        if(s==="na")return '<div class="oli"><span class="odot na"></span><span style="color:var(--muted)">'+esc(it.l.replace("ชิ้นงาน ",""))+': ไม่มี</span></div>';
        return '<div class="oli"><span class="odot '+s+'" title="'+st3Label(s)+'"></span><span>'+esc(it.l.replace("ชิ้นงาน ",""))+(it.text&&v.text?" ("+esc(v.text)+")":"")+(it.mode&&v.date?' <small>· '+(v.mode==="online"?"Online":"On site")+'</small>'+(v.mode==="online"&&v.meet&&/^https?:\/\//.test(v.meet)?' <a href="'+esc(v.meet)+'" target="_blank" rel="noopener" style="font-size:11px">Meeting ↗</a>':""):"")+'</span>'+(due?(alertOf(vt)&&alertOf(vt)!=="ok"?duePill(vt):'<small class="num">'+fmtD(due)+'</small>'):"")+'</div>';}).join("")+
      (g.brief?briefBox(o):"")+'</div>';}).join("")+'</div>';
}
function wire(v){
  const root=$("#view");
  root.querySelectorAll("[data-task]").forEach(el=>{el.addEventListener("click",()=>openAnyTask(el.dataset.task));el.addEventListener("keydown",e=>{if(e.key==="Enter"&&el.tagName!=="BUTTON")el.click();});});
  root.querySelectorAll("[data-goteam]").forEach(b=>b.addEventListener("click",()=>{UI.team=b.dataset.goteam;UI.assignee="";go("board");}));
  root.querySelectorAll("[data-newtask]").forEach(b=>b.addEventListener("click",()=>openOrder(UI.project||"")));
  root.querySelectorAll("[data-order]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();if(e.target.closest("a"))return;openOrder(b.dataset.order,b.dataset.osec);}));
  if(v==="board"){
    root.querySelectorAll("[data-fteam]").forEach(b=>b.addEventListener("click",()=>{UI.team=b.dataset.fteam;UI.assignee="";render();}));
    const fa=$("#fAssignee");fa&&fa.addEventListener("change",e=>{UI.assignee=e.target.value;render();});
    const fp=$("#fProject");fp&&fp.addEventListener("change",e=>{UI.project=e.target.value;UI.ep="";render();});
    const fe=$("#fEp");fe&&fe.addEventListener("change",e=>{UI.ep=e.target.value;render();});
    const fh=$("#fHide");fh&&fh.addEventListener("change",e=>{UI.hideDone=e.target.checked;render();});
    const fq=$("#fQ");if(fq){let tmr;fq.addEventListener("input",e=>{clearTimeout(tmr);tmr=setTimeout(()=>{UI.q=e.target.value;render();const n=$("#fQ");n.focus();n.setSelectionRange(n.value.length,n.value.length);},250);});}
    root.querySelectorAll("[data-addtaskproj]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();const pid=b.dataset.addtaskproj;if(pid)openOrder(pid);else openTask(null,{projectId:"",episodeId:""});}));
    root.querySelectorAll("[data-editproject]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();openProject(project(b.dataset.editproject));}));
    root.querySelectorAll("[data-alert]").forEach(b=>b.addEventListener("click",()=>{UI.alert=UI.alert===b.dataset.alert?"":b.dataset.alert;render();}));
    root.querySelectorAll("[data-mode]").forEach(b=>b.addEventListener("click",()=>{UI.mode=b.dataset.mode;render();}));
  }
  if(v==="editorq")wireEditorQ(root);
  if(v==="rs"){root.querySelectorAll("[data-rskind]").forEach(b=>b.addEventListener("click",()=>{UI.rsKind=b.dataset.rskind;render();}));root.querySelectorAll("[data-rspast]").forEach(b=>b.addEventListener("click",()=>{UI.rsPast=!UI.rsPast;render();}));
    root.querySelectorAll("[data-rsq]").forEach(b=>b.addEventListener("click",()=>openGeneral(S.queues.find(x=>x.id===b.dataset.rsq))));root.querySelectorAll("[data-rsep]").forEach(b=>b.addEventListener("click",()=>openEpisode(S.episodes.find(x=>x.id===b.dataset.rsep))));
    root.querySelectorAll("[data-rsp]").forEach(b=>b.addEventListener("click",()=>{const p=project(b.dataset.rsp);p&&openProject(p);}));root.querySelectorAll("[data-rsadd]").forEach(b=>b.addEventListener("click",()=>openQueue(todayISO(),"research")));
    const jq=$("#jcQ");if(jq){jq.addEventListener("input",e=>{UI.jcQ=e.target.value;const pos=e.target.selectionStart;render();const n=$("#jcQ");if(n){n.focus();try{n.setSelectionRange(pos,pos);}catch(x){}}});}
    root.querySelectorAll("[data-jcedit]").forEach(b=>b.addEventListener("click",()=>openJobCode(b.dataset.jcedit)));
    if(canWrite){root.querySelectorAll("[data-jcdrag]").forEach(b=>{b.addEventListener("dragstart",e=>{e.dataTransfer.setData("text/plain","jcq:"+b.dataset.jcdrag);e.dataTransfer.effectAllowed="move";b.classList.add("dragging");});b.addEventListener("dragend",()=>b.classList.remove("dragging"));});
      root.querySelectorAll("[data-jcdrop]").forEach(z=>{z.addEventListener("dragover",e=>{e.preventDefault();z.classList.add("over");});z.addEventListener("dragleave",e=>{if(!z.contains(e.relatedTarget))z.classList.remove("over");});
        z.addEventListener("drop",e=>{e.preventDefault();z.classList.remove("over");const t=e.dataTransfer.getData("text/plain")||"";if(!t.startsWith("jcq:"))return;const q=S.queues.find(x=>x.id===t.slice(4));if(!q)return;
          const k=z.dataset.jcdrop;if(jcKey(q.code)===k)return;const g=k?jobCodes().find(x=>x.key===k):null;act(()=>patchDoc("queues",q.id,{code:g?g.code:""}));});});}}
  if(v==="tiein"){root.querySelectorAll("[data-tie]").forEach(b=>b.addEventListener("click",()=>openTiein(b.dataset.tie,b.dataset.tiebrand)));root.querySelectorAll("[data-tip]").forEach(b=>b.addEventListener("click",()=>{const p=project(b.dataset.tip);p&&openProject(p);}));}
  if(v==="backup"){root.querySelectorAll("[data-bk]").forEach(b=>b.addEventListener("click",()=>openBackup(b.dataset.bk,b.dataset.bkkey)));root.querySelectorAll("[data-bkkind]").forEach(b=>b.addEventListener("click",()=>{UI.bkKind=b.dataset.bkkind;render();}));root.querySelectorAll("[data-bkdone]").forEach(b=>b.addEventListener("click",()=>{UI.bkDone=!UI.bkDone;render();}));}
  if(v==="calendar"){
    root.querySelectorAll("[data-calnav]").forEach(b=>b.addEventListener("click",()=>{const n=Number(b.dataset.calnav);if(n===0){const t=new Date();UI.calY=t.getFullYear();UI.calM=t.getMonth();}else{const d=new Date(UI.calY,UI.calM+n,1);UI.calY=d.getFullYear();UI.calM=d.getMonth();}render();}));
    root.querySelectorAll("[data-calkind]").forEach(b=>b.addEventListener("click",()=>{UI.calShow[b.dataset.calkind]=!UI.calShow[b.dataset.calkind];render();}));
    const cp=$("#calProj");cp&&cp.addEventListener("change",e=>{UI.calProj=e.target.value;render();});
    const ct=$("#calTape");ct&&ct.addEventListener("change",e=>{UI.calTape=e.target.value;render();});
    root.querySelectorAll("[data-addq]").forEach(b=>b.addEventListener("click",()=>openQueue(b.dataset.addq)));
    root.querySelectorAll(".ev[data-ev]").forEach(b=>{b.addEventListener("click",e=>{e.stopPropagation();openEv(CAL_EVS[Number(b.dataset.ev)]);});
      if(canWrite){b.addEventListener("dragstart",e=>{e.dataTransfer.setData("text/plain",b.dataset.ev);b.classList.add("dragging");});b.addEventListener("dragend",()=>b.classList.remove("dragging"));}});
    root.querySelectorAll(".day[data-day]").forEach(d=>{d.addEventListener("click",()=>{if(canWrite)openQueue(d.dataset.day);});
      if(canWrite){d.addEventListener("dragover",e=>{e.preventDefault();d.classList.add("over");});d.addEventListener("dragleave",()=>d.classList.remove("over"));
        d.addEventListener("drop",async e=>{e.preventDefault();d.classList.remove("over");const ev=CAL_EVS[Number(e.dataTransfer.getData("text/plain"))];if(!ev||ev.date===d.dataset.day)return;
          act(()=>moveEvent(ev,d.dataset.day));});}});
  }
  if(v==="projects"){
    root.querySelectorAll("[data-newproject]").forEach(b=>b.addEventListener("click",()=>openProject()));
    root.querySelectorAll("[data-editproject]").forEach(b=>b.addEventListener("click",()=>openProject(project(b.dataset.editproject))));
    root.querySelectorAll("[data-ptie]").forEach(b=>b.addEventListener("click",()=>{UI.ptie=!UI.ptie;render();}));
    root.querySelectorAll("[data-pdone]").forEach(b=>b.addEventListener("click",()=>{UI.pDone=!UI.pDone;render();}));
    root.querySelectorAll("button[data-pgroup]").forEach(b=>b.addEventListener("click",()=>{UI.pgroup=b.dataset.pgroup;UI.pOpen={};pref.set("pgroup",UI.pgroup);render();}));
    root.querySelectorAll(".pgrp-b").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();UI.pOpen[b.dataset.pgrp]=b.getAttribute("aria-expanded")!=="true";render();}));
    const pw=$("#pWho");pw&&pw.addEventListener("change",e=>{UI.pwho=e.target.value;render();});
    const pq=$("#pQ");if(pq){pq.addEventListener("input",e=>{UI.pq=e.target.value;const pos=e.target.selectionStart;render();const n=$("#pQ");if(n){n.focus();try{n.setSelectionRange(pos,pos);}catch(x){}}});}
    root.querySelectorAll("[data-ptape]").forEach(b=>b.addEventListener("click",()=>{UI.ptape=b.dataset.ptape;render();}));
    root.querySelectorAll("[data-addtaskproj]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();const pid=b.dataset.addtaskproj;if(pid)openOrder(pid);else openTask(null,{projectId:"",episodeId:""});}));
    root.querySelectorAll("[data-pmode]").forEach(b=>b.addEventListener("click",()=>{UI.pmode=b.dataset.pmode;render();}));
    root.querySelectorAll("tr[data-openproject]").forEach(tr=>tr.addEventListener("click",e=>{if(e.target.closest("button"))return;openProject(project(tr.dataset.openproject));}));
    root.querySelectorAll("[data-viewproject]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();UI.project=b.dataset.viewproject;UI.ep="";UI.team="all";UI.assignee="";go("board");}));
    root.querySelectorAll("tr[data-openproject]").forEach(tr=>tr.style.cursor="pointer");
  }
  if(v==="team"){
    root.querySelectorAll("[data-newmember]").forEach(b=>b.addEventListener("click",()=>openMember(null,b.dataset.newmember||"")));
    root.querySelectorAll("[data-editmember]").forEach(b=>b.addEventListener("click",e=>{e.stopPropagation();openMember(member(b.dataset.editmember));}));
    root.querySelectorAll("[data-member]").forEach(el=>{el.addEventListener("click",()=>{UI.assignee=el.dataset.member;UI.team="all";UI.project="";go("board");});el.addEventListener("keydown",e=>{if(e.key==="Enter")el.click();});});
  }
}
function wireEditorQ(root){
  root.querySelectorAll("[data-newjob]").forEach(b=>b.addEventListener("click",()=>openEdJob()));
  root.querySelectorAll("[data-hol]").forEach(b=>b.addEventListener("click",openHolidays));
  root.querySelectorAll("[data-qtab]").forEach(b=>b.addEventListener("click",()=>{UI.qtab=b.dataset.qtab;render();}));
  root.querySelectorAll("[data-clearq]").forEach(b=>{let armed=false;b.addEventListener("click",()=>{if(!armed){armed=true;b.textContent="กดอีกครั้งเพื่อยืนยัน";setTimeout(()=>{armed=false;if(b.isConnected)b.textContent="ล้างคิว";},4000);return;}act(()=>clearQueue(b.dataset.clearq));});});
  root.querySelectorAll("[data-gap]").forEach(b=>b.addEventListener("click",()=>openGapFill(b.dataset.gap,b.dataset.gs,b.dataset.ge,+b.dataset.gn||0)));
  root.querySelectorAll("[data-gcompact]").forEach(b=>b.addEventListener("click",()=>{UI.gCompact=UI.gCompact===false;pref.set("gCompact",UI.gCompact?"1":"0");render();}));
  root.querySelectorAll("details.gkey").forEach(d=>d.addEventListener("toggle",()=>{UI.gKey=d.open;}));
  root.querySelectorAll("[data-gnav]").forEach(b=>b.addEventListener("click",()=>{const n=+b.dataset.gnav;UI.gStart=n?isoAdd(UI.gStart,n):isoAdd(todayISO(),-7);render();}));
  root.querySelectorAll(".gbar").forEach(bar=>{
    let sx=0,sy=0,moved=false,drag=false;
    bar.addEventListener("pointerdown",e=>{if(e.button!==0)return;sx=e.clientX;sy=e.clientY;moved=false;drag=true;if(canWrite)bar.setPointerCapture(e.pointerId);});
    bar.addEventListener("pointermove",e=>{if(!drag||!canWrite)return;const dx=e.clientX-sx,dy=e.clientY-sy;if(!moved&&Math.abs(dx)<5&&Math.abs(dy)<5)return;moved=true;bar.classList.add("dragging");bar.style.transform="translate("+dx+"px,"+dy+"px)";});
    bar.addEventListener("pointerup",e=>{if(!drag)return;drag=false;bar.classList.remove("dragging");bar.style.transform="";
      const {gj,gp,gpart}=bar.dataset;
      if(!moved){if(gj)openEdJob(find("edjobs",gj));else if(gpart)openPartAs(gp,gpart);else openOrder(gp,"editor");return;}
      const X=UI.gX||[],lr=bar.parentElement.getBoundingClientRect(),dayAt=px=>{let i=0;while(i<X.length-2&&X[i+1]<=px)i++;return i;},shift=X.length>1?dayAt(e.clientX-lr.left)-dayAt(sx-lr.left):Math.round((e.clientX-sx)/GW);bar.style.visibility="hidden";const tgt=SR.elementsFromPoint(e.clientX,e.clientY).find(x=>x.classList&&x.classList.contains("grow"));bar.style.visibility="";
      const row=(tgt&&tgt.dataset.row)||null;
      act(()=>gj?shiftJob(gj,shift,row):gpart?shiftPart(gp,gpart,shift,row):shiftQueue(gp,shift,row));
    });
    bar.addEventListener("pointercancel",()=>{drag=false;bar.style.transform="";bar.classList.remove("dragging");});
  });
}

  /* ---------- forms ---------- */
  /** onSubmit(fd, ctl) returns an error text, or the save. ctl.first = the form as it opened and
   * ctl.force = "save again after the conflict warning"; both go on to the shared save rules. */
  function openTiein(idx,brand){
    const h0=find("settings","tieins"),L0=tieContracts(),isNew=idx==="new",i=isNew?-1:+idx,c=isNew?{brand:brand||"",slots:"",start:"",end:"",note:""}:L0[i];if(!c)return;
    const names=[...new Set(S.projects.flatMap(tieList))],k0=tieKey(c.brand);
    // The project's Tie-in field is the one source of "which tapes carry this brand"; the contract only adds each tape's air link.
    const links=new Map((Array.isArray(c.tapes)?c.tapes:[]).filter(t=>t&&t.projectId).map(t=>[t.projectId,t.link||""]));
    const R0=S.projects.filter(p=>k0&&(tieList(p).some(t=>tieKey(t)===k0)||links.has(p.id))).map(p=>({projectId:p.id,link:links.get(p.id)||""}));
    const PO=S.projects.slice().sort((a,b)=>(b.airDate||"").localeCompare(a.airDate||"")||String(a.name).localeCompare(String(b.name),"th"));
    const airTxt=id=>{const p=project(id);return p&&p.airDate?"ออก "+fmtD(p.airDate)+" "+(+p.airDate.slice(0,4)+543):p?"ยังไม่มีวันออกอากาศ":"";};
    const row=t=>'<div class="ti-row"><select name="ti_p">'+opts([{v:"",l:"— เลือกเทป —"}].concat(PO.map(p=>({v:p.id,l:p.name}))),t.projectId||"")+'</select><span class="ti-air">'+esc(airTxt(t.projectId))+'</span><input type="url" name="ti_l" maxlength="500" placeholder="ลิงก์ออกอากาศ https://…" value="'+esc(t.link||"")+'"><button type="button" class="btn sm" data-tirm aria-label="เอาเทปออก">×</button></div>';
    const body=f("แบรนด์ / ลูกค้า",'<input name="brand" list="tiBrands" maxlength="60" required value="'+esc(c.brand)+'" placeholder="เช่น ISUZU"><datalist id="tiBrands">'+names.map(t=>'<option value="'+esc(t)+'">').join("")+'</datalist>',true)+
      f("จำนวนชิ้นงานที่ซื้อ",'<input type="number" name="slots" min="0" max="999" step="1" required value="'+esc(c.slots)+'">')+'<div></div>'+
      f("เริ่มสัญญา",'<input type="date" name="start" value="'+esc(c.start||"")+'">')+f("สิ้นสุดสัญญา",'<input type="date" name="end" value="'+esc(c.end||"")+'">')+
      f("เทปที่ Tie-in · วันออกอากาศ · ลิงก์ออกอากาศ",'<div id="tiRows">'+R0.map(row).join("")+'</div>'+(canWrite?'<button type="button" class="btn sm" id="tiAdd" style="margin-top:6px">+ เพิ่มเทป</button>':""),true)+
      f("หมายเหตุ",'<textarea name="note" maxlength="500" placeholder="เช่น รวม SPOT 2 ชิ้น">'+esc(c.note||"")+'</textarea>',true)+
      '<p class="full none" style="margin:0;font-size:12px">เพิ่มหรือเอาเทปออกตรงนี้ จะอัปเดตช่อง Tie-in ของโปรเจกต์นั้นให้ด้วย · วันออกอากาศใช้ของโปรเจกต์ แก้ได้ที่หน้าโปรเจกต์</p>';
    const read=fd=>({brand:String(fd.get("brand")||"").trim(),slots:Math.max(0,Math.round(Number(fd.get("slots"))||0)),start:fd.get("start")||"",end:fd.get("end")||"",note:String(fd.get("note")||"").trim(),
      tapes:(()=>{const P=fd.getAll("ti_p"),L=fd.getAll("ti_l"),seen=new Set(),out=[];P.forEach((id,j)=>{if(!id||seen.has(id))return;seen.add(id);const l=String(L[j]||"").trim();out.push(l?{projectId:id,link:l}:{projectId:id});});return out;})()});
    openDialog(isNew?"เพิ่มสัญญา Tie-in":"Tie-in · "+c.brand,body,async(fd,ctl)=>{const v=read(fd);if(!v.brand)return "กรุณาใส่ชื่อแบรนด์";if(v.start&&v.end&&v.end<v.start)return "วันสิ้นสุดต้องอยู่หลังวันเริ่ม";
      const bad=v.tapes.find(t=>t.link&&!/^https?:\/\/\S+$/.test(t.link));if(bad)return "ลิงก์ของ "+((project(bad.projectId)||{}).name||"")+" ต้องขึ้นต้นด้วย http:// หรือ https://";
      if(L0.some((x,j)=>j!==i&&tieKey(x.brand)===tieKey(v.brand)))return "มีสัญญาของ "+v.brand+" อยู่แล้ว";
      const k1=tieKey(v.brand),want=new Set(v.tapes.map(t=>t.projectId));
      for(const p of S.projects){const cur=tieList(p),has=cur.some(t=>{const kk=tieKey(t);return kk===k0||kk===k1;});if(!has&&!want.has(p.id))continue;
        const rest=cur.filter(t=>{const kk=tieKey(t);return kk!==k0&&kk!==k1;}),next=want.has(p.id)?rest.concat([v.brand]).slice(0,10):rest;
        if(next.join("\u0001")!==cur.join("\u0001"))await patchDoc("projects",p.id,{tieIns:next});}
      v.tapes=v.tapes.filter(t=>t.link);if(!v.tapes.length)delete v.tapes;
      const L=L0.slice();if(isNew)L.push(v);else L[i]=v;L.sort((a,b)=>String(a.brand).localeCompare(String(b.brand),"th"));
      return save("settings",{id:"tieins",list:L},{base:h0,initial:{list:L0},force:ctl.force});},
      isNew?null:async()=>{await save("settings",{id:"tieins",list:L0.filter((x,j)=>j!==i)},{base:h0,initial:{list:L0},force:true});});
    const box=$("#tiRows"),wireRows=()=>box.querySelectorAll(".ti-row").forEach(r=>{if(r.dataset.w)return;r.dataset.w=1;const sel=r.querySelector("select"),d=r.querySelector(".ti-air");
      sel.addEventListener("change",()=>{d.textContent=airTxt(sel.value);});const x=r.querySelector("[data-tirm]");x&&x.addEventListener("click",()=>r.remove());});
    wireRows();const ad=$("#tiAdd");ad&&ad.addEventListener("click",()=>{box.insertAdjacentHTML("beforeend",row({}));wireRows();box.lastElementChild.querySelector("select").focus();});
  }
  function openBackup(pid,key){
    key=key==="backupExport"?"backupExport":"backup";const p=project(pid);if(!p)return;const o=orderOf(pid)||null,it=oget(o,"producer",key);
    const body=f("เทป",'<input value="'+esc(p.name)+'" disabled>',true)+
      f("สถานะ",'<select name="s">'+opts(ST3.concat([STNA]).map(x=>({v:x.k,l:x.l})),it.s||"todo")+'</select>')+
      f("วันที่ Backup",'<input type="date" name="date" value="'+esc(it.date||"")+'">')+
      f("ที่เก็บไฟล์",'<input name="where" maxlength="120" value="'+esc(it.where||"")+'" placeholder="เช่น HDD-03 / NAS /Footage/2569-12">',true)+
      f("ลิงก์ (ถ้ามี)",'<input name="link" maxlength="500" value="'+esc(it.link||"")+'" placeholder="https://drive.google.com/...">',true);
    const read=fd=>({s:fd.get("s")||"todo",date:String(fd.get("date")||""),where:String(fd.get("where")||"").trim(),link:String(fd.get("link")||"").trim()});
    openDialog(key==="backupExport"?"Backup Export":"Backup Footage",body,(fd,ctl)=>{const v=read(fd);if(v.link&&!/^https?:\/\//.test(v.link))return "ลิงก์ต้องขึ้นต้นด้วย http:// หรือ https://";
      if(v.s==="done"&&!v.date)v.date=todayISO();
      const i0=read(ctl.first);return saveOrder(pid,{producer:{[key]:v}},{base:o,initial:o?{...o,producer:{...(o.producer||{}),[key]:{...it,...i0}}}:null,force:ctl.force});});
  }
  function openDialog(title, body, onSubmit, onDelete) {
    const ro = !canWrite; let force = false, first = null, busy = false;
    form.className = "";
    form.innerHTML = '<div class="m-h"><h2>' + esc(title) + '</h2><button type="button" class="x" aria-label="ปิด" data-close>×</button></div><div class="m-b">' + body + "</div>" +
      '<div class="m-f">' + (onDelete && !ro ? '<button type="button" class="btn danger" data-del>ลบ</button>' : "") + '<span class="err" id="ferr"></span><span class="sp"></span><button type="button" class="btn" data-close>' + (ro ? "ปิด" : "ยกเลิก") + "</button>" + (ro ? "" : '<button type="submit" class="btn primary">บันทึก</button>') + "</div>";
    if (ro) form.querySelectorAll("input,select,textarea").forEach(x => { x.disabled = true; });
    form.querySelectorAll("[data-close]").forEach(b => b.addEventListener("click", () => dlg.close()));
    const mine = form.firstElementChild, here = () => dlg.open && form.firstElementChild === mine; // still this form?
    const showErr = m => { if (here()) $("#ferr").textContent = m; toast(m); };
    const del = form.querySelector("[data-del]"), sb = form.querySelector('[type="submit"]');
    const setBusy = b => { busy = b; if (sb) { sb.disabled = b; sb.textContent = b ? "กำลังบันทึก…" : "บันทึก"; } if (del) del.disabled = b; };
    if (del) {
      let armed = false;
      del.addEventListener("click", async () => {
        if (busy) return;
        if (!armed) { armed = true; del.textContent = "กดอีกครั้งเพื่อยืนยันการลบ"; return; }
        setBusy(true);
        try { const more = await onDelete(); if (more) { $("#ferr").textContent = more; del.textContent = "ลบโปรเจกต์พร้อมข้อมูลทั้งหมด"; return; } if (here()) dlg.close(); toast("ลบแล้ว"); }
        catch (e) { console.error("BLACK DOT", e); showErr(writeError(e)); } finally { setBusy(false); }
      });
    }
    form.onsubmit = async e => {
      e.preventDefault(); if (!sb || busy) return;
      form.querySelectorAll('input[type="url"]').forEach(u => { const v = u.value.trim(); if (v && !/^[a-z][a-z0-9+.-]*:/i.test(v)) u.value = "https://" + v; });
      let out; said = false;
      try { out = onSubmit(new FormData(form), { force, first: first || new FormData(form) }); } catch (x) { console.error("BLACK DOT", x); showErr(writeError(x)); return; }
      if (typeof out === "string") { showErr(out); return; }
      setBusy(true);
      try { await out; if (here()) dlg.close(); if (!said) toast("บันทึกแล้ว"); }
      catch (x) { if (x && x.code === "conflict") force = true; else console.error("BLACK DOT", x); showErr(writeError(x)); }
      finally { setBusy(false); }
    };
    if (!dlg.open) dlg.showModal();
    const f1 = form.querySelector("input:not([disabled]):not([type=hidden]),select:not([disabled])"); if (f1) f1.focus();
    queueMicrotask(() => { if (here()) first = new FormData(form); }); // after the caller has filled its pickers
  }
function openTask(t,preset){
  const isNew=!t,t0=t||null,newId=uid(),now=new Date().toISOString(); t=t||{team:UI.team!=="all"?UI.team:"Creative",status:"todo",priority:3,progress:0,revisions:0,startDate:todayISO(),projectId:UI.project||"",episodeId:UI.ep||"",assigneeId:UI.assignee||"",...(preset||{})};
  const epList=pid=>[{v:"",l:"— ไม่ระบุเทป —"}].concat(S.episodes.filter(e=>e.projectId===pid).sort((a,b)=>(Number(a.no)||0)-(Number(b.no)||0)).map(e=>({v:e.id,l:"EP."+e.no+(e.title?" · "+e.title:"")})));
  const typeOpts=tk=>[{v:"",l:"— เลือก —"}].concat(team(tk).types.map(x=>({v:x,l:x})));
  const memOpts=tk=>[{v:"",l:"— ยังไม่มอบหมาย —"}].concat(S.members.filter(m=>m.team===tk).map(m=>({v:m.id,l:m.name}))).concat(S.members.filter(m=>m.team!==tk).length?[{v:"__",l:"── ทีมอื่น ──"}]:[]).concat(S.members.filter(m=>m.team!==tk).map(m=>({v:m.id,l:m.name+" ("+m.team+")"})));
  const linked=t.projectId&&project(t.projectId);
  const body=(linked?'<p class="full notice" style="margin:0">งานนี้สร้างไว้ก่อนมีใบงาน และผูกกับโปรเจกต์ "'+esc(linked.name)+'" ถ้าย้ายไปกรอกในใบงานแล้ว กดลบงานนี้ได้เลย</p>':"")+
    f("ชื่องาน *",'<input name="title" required maxlength="140" value="'+esc(t.title)+'" placeholder="เช่น Booking สตูดิโอ, ทำ Presentation ลูกค้า">',true)+
    f("ทีม",'<select name="team" id="iTeam">'+opts(TEAMS.map(x=>({v:x.key,l:x.label})),t.team)+'</select>')+
    f("ผู้รับผิดชอบ",'<select name="assigneeId" id="iWho">'+opts(memOpts(t.team),t.assigneeId)+'</select>')+
    f("Deadline",'<input type="date" name="deadline" value="'+esc(t.deadline)+'">')+
    f("Priority",'<select name="priority">'+opts(PRIOS.map(p=>({v:p.k,l:p.l})),t.priority)+'</select>')+
    f("สถานะ",'<select name="status">'+opts(STATUSES.map(s=>({v:s.k,l:s.l})),t.status)+'</select>')+
    f("ลิงก์ Brief / ไฟล์งาน",'<input type="url" name="link" value="'+esc(t.link)+'" placeholder="https://drive.google.com/…">'+(t.link&&/^https?:\/\//.test(t.link)?'<a href="'+esc(t.link)+'" target="_blank" rel="noopener" style="font-size:12px">เปิดลิงก์ ↗</a>':""),true)+
    f("หมายเหตุ / Feedback",'<textarea name="note" maxlength="2000">'+esc(t.note)+'</textarea>',true);
  const read=fd=>{let who=fd.get("assigneeId");if(who==="__")who="";return {title:String(fd.get("title")||"").trim(),team:fd.get("team"),assigneeId:who||"",deadline:fd.get("deadline")||"",priority:Number(fd.get("priority"))||3,status:fd.get("status"),link:String(fd.get("link")||"").trim(),note:String(fd.get("note")||"")};};
  openDialog(isNew?"เพิ่มงานทั่วไป":"แก้ไขงาน",body,(fd,ctl)=>{const rec=read(fd);if(!rec.title)return "กรุณาใส่ชื่องาน";
    return saveTask({id:t.id||newId,...rec,...(isNew?{projectId:"",startDate:todayISO(),createdAt:now}:{})},{base:t0,initial:read(ctl.first),force:ctl.force});
  },isNew?null:()=>remove("tasks",t.id));
  const it=$("#iTeam");it&&it.addEventListener("change",()=>{$("#iWho").innerHTML=opts(memOpts(it.value),"");});
}
function openProject(p){
  const isNew=!p,p0=p||null,newId=uid(); p=p||{status:"Pre-production",startDate:todayISO()};
  const body=f("ชื่อโปรเจกต์ *",'<input name="name" required maxlength="120" value="'+esc(p.name)+'">',true)+
    f("Job Code",'<input name="code" maxlength="40" value="'+esc(p.code||"")+'" placeholder="เช่น BD-2569-012">')+'<div></div>'+
    f("สถานะ",'<select name="status">'+opts(PSTAT.map(x=>({v:x,l:x})),p.status)+'</select>')+
    f("ประเภทเทป",'<select name="tapeType">'+opts(TAPE.map(x=>({v:x.k,l:x.l})),p.tapeType||"normal")+'</select>')+
    f("Tie-in (คั่นหลายแบรนด์ด้วย ,)",'<input name="tieIns" list="tieList" maxlength="200" value="'+esc(tieList(p).join(", "))+'" placeholder="เช่น ISUZU"><datalist id="tieList">'+[...new Set(S.projects.flatMap(tieList).concat(["ISUZU"]))].map(t=>'<option value="'+esc(t)+'">').join("")+'</datalist>',true)+
    f("วันถ่ายทำ",'<input type="date" name="shootDate" value="'+esc(p.shootDate)+'">')+
    f("วันส่ง SPOT",'<input type="date" name="spotDate" id="pSpot" value="'+esc(p.spotDate)+'"><small class="none" id="pSpotHint"></small>')+
    f("วันส่งเทป",'<input type="date" name="tapeDate" id="pTape" value="'+esc(p.tapeDate)+'"><small class="none" id="pTapeHint"></small>')+
    f("วันออกอากาศ",'<input type="date" name="airDate" id="pAir" value="'+esc(p.airDate)+'">')+
    f("วันส่งตรวจ C&P",'<input type="date" name="dueDate" value="'+esc(p.dueDate)+'"><small class="none">'+(internalDateOf({...p,dueDate:""})?"ว่างไว้ = ตามคิว Editor ("+fmtD(internalDateOf({...p,dueDate:""}))+")":"ว่างไว้ = ตามคิว Editor (ตัด Full VDO เสร็จ)")+'</small>')+
    f("วันส่งตรวจพี่เปอร์",'<input type="date" name="perDate" value="'+esc(p.perDate)+'"><small class="none">'+(perDateOf({...p,perDate:""})?"ว่างไว้ = ตามคิว Editor ("+fmtD(perDateOf({...p,perDate:""}))+")":"ว่างไว้ = ตามคิว Editor (ส่งตรวจ C&P เสร็จ)")+'</small>')+
    '<div class="field full"><label>ทีมงานประจำโปรเจกต์</label>'+(S.members.length?TEAMS.map(tm=>{const M=S.members.filter(m=>m.team===tm.key);const cur=(p.crew&&p.crew[tm.key])||[];
      return '<div class="pick" style="--tc:'+tm.c+';margin-top:6px"><b>'+esc(tm.label)+'</b><div class="opts">'+(M.length?M.map(m=>'<label><input type="checkbox" name="crew" value="'+esc(m.id)+'"'+(cur.includes(m.id)?" checked":"")+'> '+esc(m.name)+'</label>').join(""):'<span class="none">ยังไม่มีสมาชิกในทีมนี้ (เพิ่มได้ที่แท็บ "ทีม")</span>')+'</div></div>';}).join(""):'<span class="none">ยังไม่มีสมาชิก เพิ่มได้ที่แท็บ "ทีม" ก่อน</span>')+'</div>'+
    f("หมายเหตุ",'<textarea name="note" maxlength="2000">'+esc(p.note)+'</textarea>',true);
  const used=!isNew&&(!!orderOf(p.id)||S.tasks.some(t=>t.projectId===p.id)||S.episodes.some(e=>e.projectId===p.id));
  const read=fd=>({name:String(fd.get("name")||"").trim(),code:String(fd.get("code")||"").trim(),status:fd.get("status"),tapeType:fd.get("tapeType")||"normal",tieIns:[...new Set(String(fd.get("tieIns")||"").split(/[,，]/).map(x=>x.trim()).filter(Boolean))].slice(0,10),startDate:p.startDate||"",shootDate:fd.get("shootDate")||"",dueDate:fd.get("dueDate")||"",spotDate:fd.get("spotDate")||"",perDate:fd.get("perDate")||"",airDate:fd.get("airDate")||"",tapeDate:fd.get("tapeDate")||"",note:String(fd.get("note")||""),
      crew:Object.fromEntries(TEAMS.map(tm=>[tm.key,fd.getAll("crew").filter(id=>{const m=member(id);return m&&m.team===tm.key;})]))});
  openDialog(isNew?"เพิ่มโปรเจกต์":"แก้ไขโปรเจกต์",body,(fd,ctl)=>{const rec=read(fd);if(!rec.name)return "กรุณาใส่ชื่อโปรเจกต์";
    return saveProject({id:p.id||newId,...rec},{base:p0,initial:read(ctl.first),force:ctl.force});
  },isNew?null:(()=>{let casc=false;return async()=>{if(used&&!casc){casc=true;const nT=S.tasks.filter(t=>t.projectId===p.id).length,nE=S.episodes.filter(e=>e.projectId===p.id).length,nJ=(S.edjobs||[]).filter(j=>j.projectId===p.id).length;
      return "โปรเจกต์นี้มี"+[orderOf(p.id)?"ใบงาน + คิว Editor":"",nT?"งาน "+nT+" รายการ":"",nE?"เทป "+nE:"",nJ?"งานตัดพิเศษ "+nJ:""].filter(Boolean).join(", ")+" · กดลบอีกครั้งเพื่อลบทั้งหมด (กู้คืนไม่ได้)";}
    await deleteProject(p.id);};})());
  const hint=()=>{const a=$("#pAir").value,t=$("#pTape").value,h=$("#pTapeHint");if(!h)return;
    if(t&&a&&t>a){h.innerHTML='<span class="err">วันส่งเทปอยู่หลังวันออกอากาศ</span>';return;}
    h.textContent=a?(t?"อีก "+daysLeft(t)+" วันถึงวันส่งเทป":"ว่างไว้ = ใช้วันพุธก่อนออกอากาศ ("+fmtD(tapeDue(a).wed)+")"):"ใส่วันออกอากาศก่อน หรือกำหนดวันส่งเทปเอง";};
  const hintS=()=>{const a=$("#pAir").value,t=$("#pSpot").value,h=$("#pSpotHint");if(!h)return;h.textContent=t?(a&&t>a?"":"อีก "+daysLeft(t)+" วันถึงวันส่ง SPOT"):(a?"ว่างไว้ = พุธสัปดาห์ก่อนออกอากาศ ("+fmtD(spotTarget(a))+")":"ว่างไว้ = พุธสัปดาห์ก่อนออกอากาศ");if(t&&a&&t>a)h.innerHTML='<span class="err">วันส่ง SPOT อยู่หลังวันออกอากาศ</span>';};
  ["#pAir","#pSpot"].forEach(id=>{const el=$(id);el&&el.addEventListener("input",hintS);el&&el.addEventListener("change",hintS);});hintS();
  ["#pAir","#pTape"].forEach(id=>{const el=$(id);el&&el.addEventListener("input",hint);el&&el.addEventListener("change",hint);});hint();
}
function openMember(m,teamKey){
  const isNew=!m,m0=m||null,newId=uid(); m=m||{team:teamKey||"Creative"};
  const body=f("ชื่อ / ชื่อเล่น *",'<input name="name" required maxlength="60" value="'+esc(m.name)+'">',true)+
    f("ทีม",'<select name="team">'+opts(TEAMS.map(x=>({v:x.key,l:x.label})),m.team)+'</select>')+
    f("ตำแหน่ง",'<input name="role" maxlength="60" value="'+esc(m.role)+'" placeholder="เช่น Video Editor">')+
    f("ช่องทางติดต่อ",'<input name="contact" maxlength="80" value="'+esc(m.contact)+'" placeholder="Line ID / เบอร์โทร">',true);
  const read=fd=>({name:String(fd.get("name")||"").trim(),team:fd.get("team"),role:String(fd.get("role")||"").trim(),contact:String(fd.get("contact")||"").trim()});
  openDialog(isNew?"เพิ่มสมาชิก":"แก้ไขสมาชิก",body,(fd,ctl)=>{const rec=read(fd);if(!rec.name)return "กรุณาใส่ชื่อ";
    return save("members",{id:m.id||newId,...rec},{base:m0,initial:read(ctl.first),force:ctl.force});
  },isNew?null:()=>remove("members",m.id));
}
function openAnyTask(id){const t=findTask(id);if(!t)return;if(t.job)openEdJob(S.edjobs.find(j=>j.id===t.jobId));else if(t.virtual)openOrder(t.projectId,t.sec);else openTask(t);}
function openEv(ev){if(ev.ref==="order"){openOrder(ev.id,"creative");return;}if(ev.ref==="q"){openGeneral(S.queues.find(x=>x.id===ev.id));return;}if(ev.ref==="ep")openEpisode(S.episodes.find(x=>x.id===ev.id));else openProject(project(ev.id));}
function genFields(q){q=q||{};return f("ชื่อคิว *",'<input name="gTitle" maxlength="120" value="'+esc(q.title)+'" placeholder="เช่น ประชุมลูกค้า, เช็คโลเคชัน, Fitting">',true)+
  '<div class="field" data-jcf><label>Job Code</label><input name="gCode" maxlength="40" list="jcList" autocomplete="off" style="font-family:var(--mono)" value="'+esc(q.code||"")+'" placeholder="เช่น BK69-43"><datalist id="jcList">'+jobCodes().map(g=>'<option value="'+esc(g.code)+'">'+esc(g.title||g.projects.map(p=>p.name).join(", "))+'</option>').join("")+'</datalist></div><div data-jcf></div>'+
  f("เวลา",'<input type="time" name="gTime" value="'+esc(q.time)+'">')+
  f("สถานที่",'<input name="gPlace" maxlength="80" value="'+esc(q.place)+'">')+
  f("รูปแบบ",'<div class="pick" style="--tc:var(--ink)"><div class="opts">'+[["onsite","On site"],["online","Online"]].map(([v,l])=>'<label style="white-space:nowrap"><input type="radio" name="gMode" value="'+v+'"'+(q.mode===v?" checked":"")+'> '+l+'</label>').join("")+'</div></div>',true)+
  (()=>{const tm=TEAMS.find(t=>t.key==="Creative")||{c:"var(--ink)"},M=S.members.filter(m=>m.team==="Creative"),cur=Array.isArray(q.who)?q.who:[];
    return f("Creative",'<div class="pick" style="--tc:'+tm.c+'"><div class="opts">'+(M.length?M.map(m=>'<label><input type="checkbox" name="gWho" value="'+esc(m.id)+'"'+(cur.includes(m.id)?" checked":"")+'> '+esc(m.name)+'</label>').join(""):'<span class="none">ยังไม่มีสมาชิกทีม Creative (เพิ่มได้ที่แท็บ "ทีม")</span>')+'</div></div>',true);})()+
  f("หมายเหตุ",'<textarea name="gNote" maxlength="1000">'+esc(q.note)+'</textarea>',true);}
function genData(fd,date){const md=fd.get("gMode");return {date,title:String(fd.get("gTitle")||"").trim(),time:fd.get("gTime")||"",place:String(fd.get("gPlace")||"").trim(),mode:md==="onsite"||md==="online"?md:"",who:fd.getAll("gWho").map(String),code:String(fd.get("gCode")||"").trim(),note:String(fd.get("gNote")||"")};}
function jcShow(form,cat){form.querySelectorAll("[data-jcf]").forEach(x=>{x.hidden=!(cat==="research"||cat==="shootx");});}
function openGeneral(q){
  if(!q)return;
  const QC={research:"Research",meeting:"Meeting",shootx:"ถ่ายทำเพิ่มเติม"};if(q.cat==="yindee")QC.yindee="คิวรายการ YINDEE (เลิกใช้แล้ว)";else if(!QC[q.cat])QC.general="คิวทั่วไป (เลิกใช้แล้ว)";const cur=QC[q.cat]?q.cat:"general";
  const body=f("วันที่",'<input type="date" name="date" value="'+esc(q.date)+'">')+f("ประเภทคิว",'<select name="cat">'+opts(Object.keys(QC).map(k=>({v:k,l:QC[k]})),cur)+'</select>')+genFields(q);
  const read=fd=>{const d={...genData(fd,fd.get("date")),cat:QC[fd.get("cat")]?fd.get("cat"):"general"};if(d.cat!=="research"&&d.cat!=="shootx")d.code=q.code||"";return d;};
  openDialog(QC[cur],body,(fd,ctl)=>{const d=read(fd);if(!d.date)return "กรุณาเลือกวันที่";if(!d.title)return "กรุณาใส่ชื่อคิว";
    return save("queues",{id:q.id,...d},{base:q,initial:read(ctl.first),force:ctl.force});},()=>remove("queues",q.id));
  const cs=form.querySelector('[name="cat"]');jcShow(form,cur);cs&&cs.addEventListener("change",()=>jcShow(form,cs.value));
}
function openJobCode(key){
  const isNew=key==="new",g=isNew?{key:"",code:"",title:"",note:"",reg:-1,projects:[],items:[]}:jobCodes().find(x=>x.key===key);if(!g)return;
  const h0=find("settings","jobcodes"),L0=jcRegistry(),today=todayISO();
  const free=rsResearch().map(r=>({...r,kind:"research"})).concat(rsShoots().filter(r=>r.x).map(r=>({...r,kind:"shootx"}))).filter(r=>!jcKey(r.q.code)).sort((a,b)=>(b.date>=today)-(a.date>=today)||(a.date>=today?a.date.localeCompare(b.date):b.date.localeCompare(a.date)));
  const body=f("Job Code *",'<input name="code" maxlength="40" style="font-family:var(--mono)" value="'+esc(g.code)+'"'+(isNew?' required placeholder="เช่น BK69-43"':' readonly')+'>')+'<div></div>'+
    (g.projects.length&&!g.title?'<input type="hidden" name="title" value=""><p class="full" style="margin:0;font-size:13px">โปรเจกต์ <b>'+esc(g.projects.map(p=>p.name).join(", "))+'</b></p>':f("ชื่องาน / รายละเอียดสั้น ๆ",'<input name="title" maxlength="120" value="'+esc(g.title)+'" placeholder="เช่น ISUZU ซีซัน 2">',true))+
    f("หมายเหตุ",'<textarea name="note" maxlength="1000">'+esc(g.note)+'</textarea>',true)+
    (canWrite?f("เพิ่มคิวที่ยังไม่มี Job Code เข้าโค้ดนี้",free.length?'<div class="jc-pick">'+free.map(r=>'<label><input type="checkbox" name="jcq" value="'+esc(r.q.id)+'"> <span class="num">'+fmtD(r.date)+'</span> <span class="jc-k">'+JCK[r.kind]+'</span> '+esc(r.q.title||"")+'</label>').join("")+'</div>':'<p class="empty" style="padding:4px 0">ทุกคิว Research และถ่ายทำเพิ่มเติมมี Job Code แล้ว</p>',true):"")+
    (!isNew&&g.items.length?'<p class="full" style="margin:0;color:var(--muted);font-size:13px">โค้ดนี้มี '+g.items.length+' คิว · เปลี่ยน Job Code ของคิวได้โดยลากคิวไปการ์ดอื่น หรือแก้ในคิวนั้น'+(g.projects.length?" · คิวถ่ายทำใช้ Job Code ของโปรเจกต์ (แก้ที่หน้าโปรเจกต์)":"")+'</p>':"");
  const read=fd=>({code:isNew?String(fd.get("code")||"").trim():g.code,title:String(fd.get("title")||"").trim(),note:String(fd.get("note")||"")});
  openDialog(isNew?"เพิ่ม Job Code":"Job Code "+g.code,body,async(fd,ctl)=>{const d=read(fd),k=jcKey(d.code);if(!k)return "กรุณาใส่ Job Code";
    if(isNew&&jobCodes().some(x=>x.key===k))return "มี Job Code นี้อยู่แล้ว";
    const ids=fd.getAll("jcq").map(String),i0=ctl.first?read(ctl.first):d;
    if(isNew||d.title!==i0.title||d.note!==i0.note||g.reg<0){const L=L0.slice(),e={code:d.code,title:d.title,note:d.note};if(g.reg>=0)L[g.reg]=e;else L.push(e);
      await save("settings",{id:"jobcodes",list:L},{base:h0,initial:{list:L0},force:ctl.force});}
    for(const id of ids)await patchDoc("queues",id,{code:d.code});},
    !isNew&&g.reg>=0?async()=>{await save("settings",{id:"jobcodes",list:L0.filter((x,j)=>j!==g.reg)},{base:h0,initial:{list:L0},force:true});}:null);
}
function openQueue(date,m0){
  let mode=m0||(S.projects.length?"proj":"research");const newId=uid();
  const pid0=S.projects.length?S.projects[0].id:"";
  const epOpts=(pid,kind)=>{const E=S.episodes.filter(e=>e.projectId===pid).sort((a,b)=>(Number(a.no)||0)-(Number(b.no)||0));
    const nx=(E.length?Math.max(...E.map(e=>Number(e.no)||0)):0)+1;
    return [{v:"__new",l:"+ เทปใหม่ (EP."+nx+")"}].concat(kind==="shoot"?[{v:"__proj",l:"ทั้งโปรเจกต์ (ไม่ระบุ EP.)"}]:[]).concat(E.map(e=>{const cur=kind==="shoot"?e.shootDate:e.airDate;return {v:e.id,l:"EP."+e.no+(e.title?" · "+e.title:"")+(cur?" (ตอนนี้ "+fmtD(cur)+")":"")};}));};
  const body='<div class="full"><div class="qseg" role="group" aria-label="ชนิดคิว"><button type="button" data-qm="proj">ถ่ายทำ / ออกอากาศ</button><button type="button" data-qm="research">Research</button><button type="button" data-qm="meeting">Meeting</button><button type="button" data-qm="shootx">ถ่ายทำเพิ่มเติม</button></div></div>'+
    f("วันที่",'<input type="date" name="date" value="'+esc(date)+'">')+'<div></div>'+
    '<div class="full qgrp" id="qProjF">'+(S.projects.length?
      f("ประเภทคิว",'<select name="kind" id="qKind"><option value="shoot">ถ่ายทำ</option><option value="air">ออกอากาศ</option></select>')+
      f("โปรเจกต์",'<select name="projectId" id="qProj">'+opts(S.projects.map(p=>({v:p.id,l:(p.code?p.code+" · ":"")+p.name})),pid0)+'</select>')+
      f("เทป",'<select name="ep" id="qEp">'+opts(epOpts(pid0,"shoot"),"__new")+'</select>',true)+
      '<p class="full" style="margin:0;color:var(--muted);font-size:13px">วันที่นี้จะบันทึกลงในโปรเจกต์หรือเทปนั้นด้วย ถ้าเลือกเทปที่มีวันอยู่แล้ว วันเดิมจะถูกเปลี่ยนเป็นวันนี้</p>'
      :'<p class="full empty">ยังไม่มีโปรเจกต์ สร้างที่แท็บ "โปรเจกต์" ก่อน หรือใช้ "คิวทั่วไป"</p>')+'</div>'+
    '<div class="full qgrp" id="qGenF">'+genFields()+'<p class="full" style="margin:0;color:var(--muted);font-size:13px" id="qGenHint"></p></div>';
  openDialog("เพิ่มคิว",body,fd=>{
    const dt=fd.get("date");if(!dt)return "กรุณาเลือกวันที่";
    if(mode!=="proj"){const d=genData(fd,dt);if(!d.title)return "กรุณาใส่ชื่อคิว";if(mode!=="research"&&mode!=="shootx")delete d.code;return save("queues",{id:newId,...d,cat:mode==="research"||mode==="meeting"||mode==="shootx"?mode:"meeting",createdAt:new Date().toISOString()});}
    const kind=fd.get("kind"),pid=fd.get("projectId"),ep=fd.get("ep");
    if(!pid)return "กรุณาเลือกโปรเจกต์ หรือเปลี่ยนเป็นคิวทั่วไป";
    const field=kind==="shoot"?"shootDate":"airDate";
    if(ep==="__proj")return patchDoc("projects",pid,{shootDate:dt});
    if(ep==="__new"){const E=S.episodes.filter(e=>e.projectId===pid);const nx=(E.length?Math.max(...E.map(e=>Number(e.no)||0)):0)+1;
      return save("episodes",{id:newId,projectId:pid,no:nx,tapeType:(project(pid)||{}).tapeType||"normal",title:"",link:"",note:"",steps:{},shootDate:kind==="shoot"?dt:"",airDate:kind==="air"?dt:"",createdAt:new Date().toISOString()});}
    return patchDoc("episodes",ep,{[field]:dt});
  });
  const setMode=m=>{mode=m;form.querySelectorAll("[data-qm]").forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.qm===m)));$("#qProjF").hidden=m!=="proj";$("#qGenF").hidden=m==="proj";jcShow(form,m);
    $("#qGenHint").textContent=m==="research"?"คิว Research จะขึ้นในปฏิทินเป็นสีเขียวน้ำทะเล":m==="shootx"?"ถ่ายทำเพิ่มเติม (เช่น ถ่าย insert) จะขึ้นในปฏิทินสีเดียวกับถ่ายทำ และในแท็บ Shooting โดยไม่เปลี่ยนวันถ่ายทำของโปรเจกต์":"คิว Meeting จะขึ้นในปฏิทินเป็นสีชมพู";
    const ti=form.querySelector('[name="gTitle"]');if(ti)ti.placeholder=m==="research"?"เช่น หาข้อมูลแขก EP.3, Research โลเคชัน":m==="shootx"?"เช่น ถ่าย insert เพิ่มเติม สงกรานต์ อิสสระ":"เช่น ประชุมลูกค้า ISUZU, ประชุมทีม";
    if(m!=="proj"){ti&&ti.focus();}};
  form.querySelectorAll("[data-qm]").forEach(b=>b.addEventListener("click",()=>setMode(b.dataset.qm)));setMode(mode);
  const k=$("#qKind"),pj=$("#qProj"),e=$("#qEp");if(k&&pj&&e){const refresh=()=>{e.innerHTML=opts(epOpts(pj.value,k.value),"__new");};k.addEventListener("change",refresh);pj.addEventListener("change",refresh);}
}
function openOrder(pid,focusSec){
  pid=pid||"";const o=pid?orderOf(pid)||null:null,now=new Date().toISOString();const cur=o||{};let imgs=((oget(cur,"creative","activity").images)||[]).slice();const imgs0=imgs.slice();
  const memOpts=(tk,curId)=>{const L=S.members.filter(m=>m.team===tk).map(m=>({v:m.id,l:m.name}));const c=member(curId);if(c&&c.team!==tk)L.push({v:c.id,l:c.name+" ("+c.team+")"});
    return [{v:"",l:L.length?"— เลือกผู้รับผิดชอบ —":"— ยังไม่มีสมาชิกทีม "+tk+" —"}].concat(L);};
  const radios=(name,val,na)=>'<div class="st3" role="radiogroup">'+(na?[STNA].concat(ST3):ST3).map(x=>'<label class="st3-'+x.k+'"><input type="radio" name="'+name+'" value="'+x.k+'"'+((val||"todo")===x.k?" checked":"")+'><span>'+x.l+'</span></label>').join("")+'</div>';
  const pCrew=(pid&&(project(pid)||{}).crew)||{};
  const secHtml=g=>{const tm=team(g.team),sd={...(cur[g.sec]||{})};
    if(g.sec==="editor"&&!edNew(sd)&&(sd.full||{}).due){const pj0=project(pid)||{};sd.full={...sd.full,end:fullEnd(sd,pj0)};sd.cmCP={...(sd.cmCP||{}),start:"",due:cpDateE(cur.editor)};sd.cmPer={...(sd.cmPer||{}),start:"",due:perDateE(cur.editor)};sd.full.due=pj0.airDate||sd.full.due;}
    if(g.sec==="editor"&&pid&&(project(pid)||{}).airDate){sd.full={...(sd.full||{}),due:project(pid).airDate};}
    if(g.sec==="editor"&&pid){const pj1=project(pid)||{};if(pj1.dueDate)sd.cmCP={...(sd.cmCP||{}),start:"",due:pj1.dueDate};if(pj1.perDate)sd.cmPer={...(sd.cmPer||{}),start:"",due:pj1.perDate};}if(!sd.assignee&&(pCrew[g.team]||[]).length)sd.assignee=pCrew[g.team][0];
    const am=member(sd.assignee),others=(pCrew[g.team]||[]).filter(x=>x!==sd.assignee).map(member).filter(Boolean);
    const whoH=pid&&g.sec!=="editor"?'<div class="owho"><span class="none">ผู้รับผิดชอบ</span> <b>'+esc(am?am.name:"ยังไม่ระบุ")+'</b>'+(others.length?' <span class="none">+ '+esc(others.map(m=>m.name).join(", "))+'</span>':"")+'<input type="hidden" name="'+g.sec+'.assignee" value="'+esc(sd.assignee||"")+'"></div>':'<select name="'+g.sec+'.assignee" aria-label="ผู้รับผิดชอบ '+esc(tm.label)+'">'+opts(memOpts(g.team,sd.assignee),sd.assignee)+'</select>';
    return '<section class="osec full" id="osec-'+g.sec+'" style="--tc:'+tm.c+'"><div class="osec-h"><h3>'+esc(tm.label)+'</h3>'+whoH+'</div>'+
      (g.brief?'<div class="obrief" data-brief></div>':"")+
      (g.sec==="editor"?(pid?'<div class="ed-pick"><label style="font-size:12px;display:inline-flex;gap:6px;align-items:center;color:var(--muted)"><input type="checkbox" id="oEdHide" checked> ซ่อน Editor ที่คิวชนกับวันด้านล่าง</label><div id="oEdNote"></div><small class="none">กรอกวันที่ของแต่ละขั้นด้านล่าง กดบันทึกแล้วขึ้นในคิว Editor ทันที</small></div>':'<div class="ed-pick"><label style="font-size:12px;display:inline-flex;gap:6px;align-items:center;color:var(--muted)"><input type="checkbox" id="oEdHide" checked> ซ่อน Editor ที่คิวชนกับช่วงวันด้านล่าง</label><div id="oEdNote"></div></div>')+'<input type="hidden" name="editor.auto" value="'+(sd.autoPlan?"1":"")+'">':"")+
      g.items.map(it=>{const v=sd[it.k]||{},n=g.sec+"."+it.k;
        if(it.activity)return '<div class="oit"><div class="oit-h"><b>'+it.l+'</b><div class="st3" role="radiogroup">'+[["no","ไม่มี"],["yes","มี"]].map(x=>'<label class="st3-'+(x[0]==="yes"?"doing":"todo")+'"><input type="radio" name="'+n+'.has" value="'+x[0]+'"'+((v.has||"no")===x[0]?" checked":"")+'><span>'+x[1]+'</span></label>').join("")+'</div></div>'+
          '<div class="oit-f" id="actF"'+(v.has==="yes"?"":" hidden")+'><div class="field full"><label>รายละเอียดบรีฟ (ส่งถึง Graphic และ Content Creator)</label><textarea name="'+n+'.brief" maxlength="3000">'+esc(v.brief)+'</textarea></div>'+
          '<div class="field full"><label>รูปประกอบ</label><div class="thumbs" id="actImgs"></div><input type="file" id="actFile" accept="image/*" multiple><small class="none" id="actMsg"></small></div></div></div>';
        if(it.sublink)return '<div class="oit"><div class="oit-h"><b>'+it.l+'</b>'+(it.st?radios(n+".s",v.s,it.na):"")+'</div><div class="sublink" data-sublink></div></div>';
        const rv=it.rev&&pid?(it.rev==="internal"?internalDateOf(project(pid)):perDateOf(project(pid))):"";
        return '<div class="oit"'+(it.clientOnly?' data-clientonly':"")+'><div class="oit-h"><b>'+it.l+(rv?' <small class="revh">'+(it.rev==="internal"?"ส่งตรวจ C&P ":"ส่งตรวจพี่เปอร์ ")+fmtD(rv)+'</small>':"")+'</b>'+(it.st?radios(n+".s",v.s,it.na):"")+'</div>'+
          ((it.text||it.link||it.dates||it.date||it.one)?'<div class="oit-f">'+
            (it.text?f(it.text,'<input name="'+n+'.text" maxlength="120" value="'+esc(v.text)+'" placeholder="'+esc(it.ph||"")+'">'):"")+
            (it.link?f(it.link,'<input type="url" name="'+n+'.link" value="'+esc(v.link)+'" placeholder="https://…">'+(v.link&&/^https?:\/\//.test(v.link)?'<a href="'+esc(v.link)+'" target="_blank" rel="noopener" style="font-size:12px">เปิดลิงก์ ↗</a>':"")):"")+
            (it.mode?'<div class="field full"><label>รูปแบบ</label><div class="st3" role="radiogroup" style="align-self:flex-start">'+[["onsite","On site"],["online","Online"]].map(x=>'<label class="st3-todo"><input type="radio" name="'+n+'.mode" value="'+x[0]+'"'+((v.mode||"onsite")===x[0]?" checked":"")+'><span>'+x[1]+'</span></label>').join("")+'</div></div>'+
              '<div class="field full" data-meet'+(v.mode==="online"?"":" hidden")+'><label>Link Meeting</label><input type="url" name="'+n+'.meet" value="'+esc(v.meet)+'" placeholder="https://meet.google.com/… หรือ Zoom / Teams">'+(v.meet&&/^https?:\/\//.test(v.meet)?'<a href="'+esc(v.meet)+'" target="_blank" rel="noopener" style="font-size:12px">เปิดลิงก์ Meeting ↗</a>':"")+'</div>':"")+
            (it.date?f("วันที่ Reserve (ขึ้นในปฏิทินคิว)",'<input type="date" name="'+n+'.date" value="'+esc(v.date)+'">'):"")+
            (it.dates?f("วันที่เริ่มงาน",'<input type="date" name="'+n+'.start" value="'+esc(v.start)+'">')+(it.dueL&&pid?f(it.dueL,'<div class="rodate num">'+(v.due?fmtD(v.due):"—")+'</div><input type="hidden" name="'+n+'.due" value="'+esc(v.due)+'"><input type="hidden" name="'+n+'.end" value="'+esc(v.end||"")+'"><small class="none">ดึงจากวันออกอากาศในโปรเจกต์</small>'):f(it.dueL||"ต้องส่งงาน",'<input type="date" name="'+n+'.due" value="'+esc(v.due)+'">'+(it.dueL?'<input type="hidden" name="'+n+'.end" value="'+esc(v.end||"")+'">':""))):"")+
            (it.one?f(it.one,'<input type="date" name="'+n+'.due" value="'+esc(v.due)+'"><small class="none">แก้ตรงนี้แล้ววันในโปรเจกต์และคิว Editor อัปเดตตาม</small>'):"")+
            (it.who?'<div class="field full"><label>Editor ที่ทำ (สลับคนได้ · เริ่ม'+SPLIT[it.k].after+')</label><select name="'+n+'.as" data-who="'+it.k+'"><option value="'+esc(v.as||"")+'"></option></select><div data-whonote></div></div>':"")+
          '</div>':"")+'</div>';}).join("")+'</section>';};
  const projOpts=[{v:"",l:"— เลือกโปรเจกต์ —"}].concat(sortProjects(S.projects).map(p=>({v:p.id,l:(p.code?p.code+" · ":"")+p.name+(orderOf(p.id)&&p.id!==pid?" (มีใบงานแล้ว)":"")})));
  const pj=pid?project(pid):null;
  const body=(pj?'<input type="hidden" name="projectId" id="oProj" value="'+esc(pid)+'"><div class="full ohead"><b>'+esc(pj.name)+'</b> '+tapeBadge(pj.tapeType||"normal")+' <span class="none" style="font-size:12px">ถ่ายทำ '+fmtD(pj.shootDate)+' · ออกอากาศ '+fmtD(pj.airDate)+' · ส่งเทป '+fmtD(tapeDateOf(pj))+'</span><br><small class="none">ทีมงาน วันถ่ายทำ/ออกอากาศ/ส่งตรวจ ดึงจากโปรเจกต์อัตโนมัติ และแก้ที่นี่ก็อัปเดตกลับไปที่โปรเจกต์ · <a href="#" data-editpj>แก้ข้อมูลโปรเจกต์</a></small></div>':f("โปรเจกต์ *",'<select name="projectId" id="oProj">'+opts(projOpts,pid)+'</select>',true))+ORDER.map(secHtml).join("");
  const read=(fd,pics)=>{const P=fd.get("projectId");const data={};let bad="";
    ORDER.forEach(g=>{const sd={assignee:fd.get(g.sec+".assignee")||""};
      g.items.forEach(it=>{const n=g.sec+"."+it.k,v={};
        if(it.activity){v.has=fd.get(n+".has")||"no";v.brief=String(fd.get(n+".brief")||"");v.images=pics.slice(0,12);}
        if(it.st)v.s=fd.get(n+".s")||"todo";
        if(it.who){const a=fd.get(n+".as")||"";v.as=a===sd.assignee?"":a;}
        if(it.text)v.text=String(fd.get(n+".text")||"").trim();
        if(it.link)v.link=String(fd.get(n+".link")||"").trim();
        if(it.date)v.date=fd.get(n+".date")||"";
        if(it.mode){v.mode=fd.get(n+".mode")||"onsite";v.meet=v.mode==="online"?String(fd.get(n+".meet")||"").trim():"";}
        if(it.dates){v.start=fd.get(n+".start")||"";v.due=fd.get(n+".due")||"";if(it.dueL)v.end=fd.get(n+".end")||"";if(v.start&&v.due&&v.due<v.start&&!bad)bad=team(g.team).label+" · "+it.l;}
        if(it.one){v.start="";v.due=fd.get(n+".due")||"";}
        sd[it.k]=v;});
      if(g.sec==="editor"){sd.autoPlan=fd.get("editor.auto")==="1";const pj=project(P);if((pj&&pj.tapeType||"normal")!=="client")sd.cmClient={...(sd.cmClient||{}),s:"na"};}
      data[g.sec]=sd;});
    return {data,bad};};
  openDialog(o?"ใบงาน":"กรอกใบงาน",body,(fd,ctl)=>{
    const P=fd.get("projectId");if(!P)return "กรุณาเลือกโปรเจกต์";const {data,bad}=read(fd,imgs);
    if(bad)return "วันต้องส่งงานของ "+bad+" ต้องไม่ก่อนวันที่เริ่มงาน";
    return saveOrder(P,{...data,...(o?{}:{createdAt:now})},{base:o,initial:read(ctl.first,imgs0).data,force:ctl.force});
  },o?(()=>remove("orders",pid)):null);
  form.classList.add("order-form");
  const updSub=()=>{const box=form.querySelector("[data-sublink]");if(!box)return;const g=n=>(form.querySelector('[name="'+n+'"]')||{}).value||"";const st=(form.querySelector('[name="editor.subtitle.s"]:checked')||{}).value||"todo";
    const ed=member(g("editor.assignee"));const s0=g("editor.subtitle.start"),d0=g("editor.subtitle.due");
    box.innerHTML='<b>ใส่ Subtitle (จากส่วน Editor)</b> '+(s0?'<span class="num">'+fmtD(s0)+(d0&&d0!==s0?" – "+fmtD(d0):"")+'</span>':'<span class="none">ยังไม่มีวันที่</span>')+' · ทำโดย '+esc(ed?ed.name:"ยังไม่ระบุ Editor")+' · '+st3Label(st);};
  form.querySelectorAll('[name^="editor."]').forEach(i=>{i.addEventListener("change",updSub);i.addEventListener("input",updSub);});
  form.querySelectorAll('[name^="editor."][type="date"]').forEach(i=>i.addEventListener("input",()=>{form.querySelector('[name="editor.auto"]').value="";}));
  const syncClient=()=>{const pj=project($("#oProj").value);const cl=pj&&(pj.tapeType||"normal")==="client";form.querySelectorAll("[data-clientonly]").forEach(x=>x.hidden=!cl);};syncClient();

  updSub();
  form.querySelectorAll('[data-who]').forEach(whoSel=>{const K=whoSel.dataset.who,ex=pid?{kind:K,id:pid}:null,nt=whoSel.parentElement.querySelector("[data-whonote]");
    const mainName=()=>{const m=member((form.querySelector('[name="editor.assignee"]')||{}).value);return "คนเดียวกับคนตัดหลัก"+(m?" ("+m.name+")":"");};
    const rng=()=>{const a=(form.querySelector('[name="editor.'+K+'.start"]')||{}).value,z=(form.querySelector('[name="editor.'+K+'.due"]')||{}).value;return a?{s:a,d:z||a}:null;};
    const re=()=>{const cur=whoSel.value;const r=rng()||{};whoSel.innerHTML=edOptionsHtml(r.s,r.d,ex,cur,false,mainName());whoSel.value=cur;if(nt)nt.innerHTML=cur?edConflictNote(cur,r.s,r.d,ex):"";};
    ['[name="editor.'+K+'.start"]','[name="editor.'+K+'.due"]','[name="editor.assignee"]'].forEach(q=>{const el=form.querySelector(q);el&&el.addEventListener("change",re);});whoSel.addEventListener("change",re);re();});
  if(pid&&form.querySelector("#osec-editor")){const H=holSet(),T=tpl(),pj=project(pid)||{};const cl=(pj.tapeType||"normal")==="client";
    const q=(k,x)=>form.querySelector('[name="editor.'+k+'.'+x+'"]');const gv=(k,x)=>(q(k,x)||{}).value||"";const sv=(k,x,v)=>{const el=q(k,x);if(el)el.value=v;};
    const wd=(a,b)=>a&&b&&b>=a?wdBetween(a,b,H):0;
    const shiftAfter=(k,prevEnd)=>{const a=gv(k,"start"),z=gv(k,"due");if(!a||!prevEnd||a>prevEnd)return z||a;const len=wd(a,z);const na=nextWork(isoAdd(prevEnd,1),H);sv(k,"start",na);const nz=addWork(na,len,H);sv(k,"due",nz);return nz;};
    let warnBox=form.querySelector("#edCasc");if(!warnBox){warnBox=document.createElement("div");warnBox.id="edCasc";warnBox.style.fontSize="12px";form.querySelector("#osec-editor").append(warnBox);}
    const cascade=src=>{let cp=gv("cmCP","due"),per=gv("cmPer","due");
      if(src==="cmCP"&&cp&&per&&per<=cp){per=addWork(cp,Math.max(1,T.cp),H);sv("cmPer","due",per);}
      if((src==="cmCP"||src==="cmPer")&&per){sv("full","end",addWork(per,Math.max(1,T.per),H));}
      let end=gv("full","end")||per||cp;
      if(cl&&gv("cmClient","start"))end=shiftAfter("cmClient",end)||end;
      end=shiftAfter("subtitle",end)||end;
      shiftAfter("online",gv("subtitle","due")||end);
      const td=pj.airDate?tapeDue(pj.airDate,pj.tapeDate):null,last=[gv("online","due"),gv("subtitle","due")].filter(Boolean).sort().pop();
      const w=[];if(td&&last&&last>td.thu)w.push("งานเสร็จ "+fmtD(last)+" เลยวันส่งเทป "+fmtD(td.wed));const sp=gv("spot","due");if(pj.airDate&&sp&&sp>spotTarget(pj.airDate,pj.spotDate))w.push("SPOT เลยวันส่ง SPOT");const ts=gv("teaser","due");if(pj.airDate&&ts&&ts>teaserTarget(pj.airDate))w.push("Teaser เลย 5 วันก่อนออกอากาศ");
      warnBox.innerHTML=w.length?w.map(x=>'<p class="err" style="margin:4px 0 0">⚠ '+esc(x)+'</p>').join(""):'<p class="none" style="margin:4px 0 0">✓ งานถัดไปเลื่อนตามให้แล้ว · กดบันทึกเพื่ออัปเดตคิว Editor</p>';};
    ["full","spot","teaser","cmCP","cmPer","cmClient","subtitle","online"].forEach(k=>["start","due"].forEach(x=>{const el=q(k,x);el&&el.addEventListener("change",()=>{const au=form.querySelector('[name="editor.auto"]');if(au)au.value="";cascade(k);});}));}
  const edSel=form.querySelector('select[name="editor.assignee"]');
  if(edSel){const edRange=()=>{let a="",z="";form.querySelectorAll('[name^="editor."][type="date"]').forEach(i=>{const v=i.value;if(!v)return;if(!a||v<a)a=v;if(!z||v>z)z=v;});return a?{s:a,d:z}:null;};
    const edRefresh=wireEdPicker(edSel,edRange,pid?{kind:"order",id:pid}:null,$("#oEdNote"),$("#oEdHide"));
    form.querySelectorAll('[name^="editor."][type="date"]').forEach(i=>i.addEventListener("change",()=>edRefresh()));}
  form.querySelectorAll('[name="creative.reserve.mode"]').forEach(r=>r.addEventListener("change",()=>{const on=(form.querySelector('[name="creative.reserve.mode"]:checked')||{}).value==="online";const mt=form.querySelector("[data-meet]");if(mt)mt.hidden=!on;}));
  const ep=form.querySelector("[data-editpj]");ep&&ep.addEventListener("click",e=>{e.preventDefault();dlg.close();setTimeout(()=>openProject(project(pid)),50);});
  const sel=$("#oProj");sel&&sel.addEventListener("change",()=>{const np=sel.value;if(np&&orderOf(np)&&np!==pid){openOrder(np);}});
  // activity toggle + brief mirror
  const briefTA=form.querySelector('[name="creative.activity.brief"]');
  const syncGA=has=>{const cur=form.querySelector('[name="graphic.activity.s"]:checked');const cv=cur?cur.value:"todo";
    const set=v=>{const r=form.querySelector('[name="graphic.activity.s"][value="'+v+'"]');if(r)r.checked=true;};
    if(!has&&cv==="todo")set("na");else if(has&&cv==="na")set("todo");};
  const mirror=(ev)=>{const has=(form.querySelector('[name="creative.activity.has"]:checked')||{}).value==="yes";const af=$("#actF");if(af)af.hidden=!has;
    if(ev&&ev.target&&ev.target.name==="creative.activity.has")syncGA(has);
    form.querySelectorAll("[data-brief]").forEach(b=>{b.innerHTML=has?briefBox({creative:{activity:{has:"yes",brief:briefTA?briefTA.value:"",images:imgs}}}):"";});};
  form.querySelectorAll('[name="creative.activity.has"]').forEach(r=>r.addEventListener("change",mirror));
  briefTA&&briefTA.addEventListener("input",mirror);
  const drawImgs=()=>{const box=$("#actImgs");if(!box)return;box.innerHTML=imgs.map((im,i)=>'<span class="th"><img src="'+esc(imgSrc(im))+'" alt="รูปประกอบ"><button type="button" class="x" data-rmimg="'+i+'" aria-label="ลบรูป">×</button></span>').join("");
    box.querySelectorAll("[data-rmimg]").forEach(b=>b.addEventListener("click",()=>{imgs.splice(+b.dataset.rmimg,1);drawImgs();mirror();}));if(!canWrite)box.querySelectorAll("button").forEach(b=>b.hidden=true);};
  drawImgs();mirror();
  if(!oget(cur,"graphic","activity").s)syncGA((form.querySelector('[name="creative.activity.has"]:checked')||{}).value==="yes");
  const fileIn=$("#actFile"),msg=$("#actMsg");
  if(fileIn){
    if(!canWrite)fileIn.hidden=true;
    fileIn.addEventListener("change",async()=>{
      const files=[...fileIn.files].filter(x=>x.type.startsWith("image/"));fileIn.value="";if(!files.length)return;
      for(const fl of files){
        if(imgs.length>=12){msg.textContent="ใส่รูปได้สูงสุด 12 รูป";break;}
        if(fl.size>10*1024*1024){msg.textContent=fl.name+" ใหญ่เกิน 10 MB";continue;}
        msg.textContent="กำลังอัปโหลด "+fl.name+"…";
        try{imgs.push({id:"",url:await store.upload(fl)});drawImgs();mirror();msg.textContent="อัปโหลดแล้ว อย่าลืมกดบันทึก";}
        catch(e){console.error("BLACK DOT upload",e);msg.textContent="อัปโหลด "+fl.name+" ไม่สำเร็จ";}
      }
    });
  }
  if(focusSec){const el=$("#osec-"+focusSec);el&&setTimeout(()=>el.scrollIntoView({block:"start"}),50);}
}
function openHolidays(){
  const h0=find("settings","holidays");const L0=holidayList().slice().sort((a,b)=>a.date.localeCompare(b.date));let L=holidayList().slice().sort((a,b)=>a.date.localeCompare(b.date));
  const draw=()=>{const box=$("#holBox");box.innerHTML=L.length?L.map((h,i)=>'<div class="ord-row"><span class="num" style="width:110px">'+fmtD(h.date)+' '+(new Date(h.date+"T00:00:00").getFullYear()+543)+'</span><b>'+esc(h.name||"วันหยุด")+'</b>'+(canWrite?'<button type="button" class="btn sm danger" data-rmh="'+i+'">ลบ</button>':"")+'</div>').join(""):'<p class="empty">ยังไม่มีวันหยุด</p>';
    box.querySelectorAll("[data-rmh]").forEach(b=>b.addEventListener("click",()=>{L.splice(+b.dataset.rmh,1);draw();}));};
  const body='<p class="full none" style="margin:0">วันหยุดเหล่านี้จะไม่ถูกนับเป็นวันทำงานในคิว Editor · เพิ่มวันหยุดบริษัทหรือวันลาของทีมได้</p>'+
    (canWrite?f("วันที่",'<input type="date" id="holD">')+f("ชื่อวันหยุด",'<input id="holN" maxlength="60" placeholder="เช่น หยุดบริษัท">')+'<div class="full"><button type="button" class="btn sm" id="holAdd">+ เพิ่มวันหยุด</button></div>':"")+
    '<div class="ord full" id="holBox" style="max-height:45vh;overflow:auto"></div>';
  openDialog("วันหยุด",body,(fd,ctl)=>save("settings",{id:"holidays",list:L},{base:h0,initial:{list:L0},force:ctl.force}));
  draw();const ad=$("#holAdd");ad&&ad.addEventListener("click",()=>{const d=$("#holD").value;if(!d){toast("เลือกวันที่ก่อน");return;}if(L.some(h=>h.date===d)){toast("มีวันนี้อยู่แล้ว");return;}L.push({date:d,name:$("#holN").value.trim()||"วันหยุด"});L.sort((a,b)=>a.date.localeCompare(b.date));$("#holD").value="";$("#holN").value="";draw();});
}
function edOptionsHtml(s,d,ex,cur,hideBusy,emptyL){
  const eds=S.members.filter(m=>m.team==="Editor").map(m=>({m,c:edConflicts(m.id,s,d,ex)})).sort((a,b)=>a.c.length-b.c.length||String(a.m.name).localeCompare(String(b.m.name),"th"));
  const out=[{v:"",l:emptyL||"— เลือก Editor —"}];
  eds.forEach(x=>{if(hideBusy&&x.c.length&&x.m.id!==cur)return;out.push({v:x.m.id,l:x.m.name+(s&&d?(x.c.length?"  ⚠ ชน "+x.c.length+" งาน":"  ✓ ว่าง"):"")});});
  const c=member(cur);if(c&&c.team!=="Editor")out.push({v:c.id,l:c.name+" ("+c.team+")"});
  return opts(out,cur);
}
function edConflictNote(as,s,d,ex){const c=edConflicts(as,s,d,ex);if(!as||!s||!d)return "";
  return c.length?'<p class="err" style="margin:4px 0 0">⚠ '+esc((member(as)||{}).name||"")+' มีคิวชนช่วง '+fmtD(s)+' – '+fmtD(d)+': '+c.map(x=>esc(x.label)+" ("+fmtD(x.s)+" – "+fmtD(x.d)+")").join(", ")+'</p>':'<p style="margin:4px 0 0;color:var(--ok);font-size:12px;font-weight:600">✓ '+esc((member(as)||{}).name||"")+' ว่างตลอดช่วงนี้</p>';}
function wireEdPicker(sel,getRange,ex,noteEl,hideCb,emptyL){
  const refresh=()=>{const r=getRange()||{};const cur=sel.value;sel.innerHTML=edOptionsHtml(r.s,r.d,ex,cur,hideCb?hideCb.checked:false,emptyL);sel.value=cur;if(noteEl)noteEl.innerHTML=edConflictNote(sel.value,r.s,r.d,ex);};
  sel.addEventListener("change",refresh);if(hideCb)hideCb.addEventListener("change",refresh);refresh();return refresh;
}
function openGapFill(as,gs,ge,n){
  const m=member(as);if(!m)return;const H=holSet();const today=todayISO();
  const unsched=S.projects.filter(p=>p.status!=="ส่งงานแล้ว"&&!edBar(orderOf(p.id)||{})).sort((a,b)=>(a.airDate||"9999").localeCompare(b.airDate||"9999"));
  const onl=[];S.orders.forEach(o=>{const p=project(o.id);if(!p||p.status==="ส่งงานแล้ว")return;const e=o.editor||{},v=e.online||{},sd=e.subtitle||{};
    if(!v.start||v.s==="na"||v.s==="done")return;const who=v.as||e.assignee||"";if(who===as)return;const ready=sd.s==="done"||sd.s==="na"?today:(sd.due?nextWork(isoAdd(sd.due,1),H):"");if(!ready)return;
    const ns=[ready,gs].sort().pop();if(ge&&ns>ge)return;if(ns>=v.start)return;const len=v.due?wdBetween(v.start,v.due,H):0;onl.push({p,o,v,ns,nd:addWork(ns,len,H),who});});
  const body='<p class="full" style="margin:0"><b>'+esc(m.name)+'</b> ว่าง '+(ge?'<span class="num">'+fmtD(gs)+(ge!==gs?" – "+fmtD(ge):"")+'</span> ('+n+' วันทำงาน)':'ตั้งแต่ <span class="num">'+fmtD(gs)+'</span>')+' · เลือกงานมาเติมช่องนี้</p>'+
    '<div class="full"><h4 style="margin:6px 0">เทปที่ยังไม่ได้วางคิว ('+unsched.length+')</h4>'+(unsched.length?'<div class="rows">'+unsched.map(p=>{const pl=p.airDate?planBack(p.airDate,(p.tapeType||"normal")==="client",p.shootDate,false,p.tapeDate,consOf(p),"",gs):null;const ec=earliestCut(p.shootDate);
      return '<div class="row" style="cursor:default"><div class="t"><div>'+esc(p.name)+' '+tapeBadge(p.tapeType||"normal")+'</div><small>'+(p.airDate?"ออกอากาศ "+fmtD(p.airDate):"ไม่มีวันออกอากาศ")+(ec&&ec>gs?' · <span class="warn">เริ่มตัดได้ '+fmtD(ec)+' (หลังถ่ายทำ)</span>':"")+(pl?' · ถ้าเริ่ม '+fmtD(pl.start)+' เสร็จ '+fmtD(pl.dE):"")+'</small></div><button type="button" class="btn sm primary" style="flex:none" data-gfq="'+esc(p.id)+'">ให้ '+esc(m.name)+' เริ่ม '+fmtD(ec&&ec>gs?ec:gs)+'</button></div>';}).join("")+'</div>':'<p class="none" style="margin:0">ไม่มี</p>')+'</div>'+
    '<div class="full"><h4 style="margin:10px 0 6px">ชิ้นงาน Online ที่ดึงมาทำเร็วขึ้นได้ ('+onl.length+')</h4>'+(onl.length?'<div class="rows">'+onl.map((x,i)=>'<div class="row" style="cursor:default"><div class="t"><div>Online · '+esc(x.p.name)+(x.v.text?" ("+esc(x.v.text)+")":"")+'</div><small>ตอนนี้ '+esc((member(x.who)||{}).name||"ยังไม่ระบุ")+' <span class="num">'+fmtD(x.v.start)+'</span> → ย้ายมา <span class="num">'+fmtD(x.ns)+(x.nd!==x.ns?" – "+fmtD(x.nd):"")+'</span> (Subtitle เสร็จแล้ว/ก่อนหน้านี้)</small></div><button type="button" class="btn sm" style="flex:none" data-gfo="'+i+'">ย้ายมาให้ '+esc(m.name)+'</button></div>').join("")+'</div>':'<p class="none" style="margin:0">ไม่มีชิ้นงาน Online ที่พร้อมทำในช่วงนี้</p>')+'</div>'+
    '<div class="full" style="margin-top:10px"><button type="button" class="btn sm" data-gfj>+ งานตัดพิเศษให้ '+esc(m.name)+' เริ่ม '+fmtD(gs)+'</button></div>';
  openDialog("เติมงานในช่องว่าง",body,()=>{});const sbt=form.querySelector('[type="submit"]');if(sbt)sbt.remove();const cbt=form.querySelector('.m-f [data-close]');if(cbt)cbt.textContent="ปิด";
  const close=()=>dlg.close();
  form.querySelectorAll("[data-gfq]").forEach(b=>b.addEventListener("click",async()=>{const p=project(b.dataset.gfq);const ec=earliestCut(p.shootDate);const st=ec&&ec>gs?ec:gs;close();
    await act(()=>startQueue(p.id,as,st));setTimeout(()=>openOrder(p.id,"editor"),80);}));
  form.querySelectorAll("[data-gfo]").forEach(b=>b.addEventListener("click",async()=>{const x=onl[+b.dataset.gfo];close();
    act(async()=>{await patchDoc("orders",x.p.id,{editor:{online:{as:as===(x.o.editor||{}).assignee?"":as,start:x.ns,due:x.v.due?x.nd:""},autoPlan:false}});toast("ย้าย Online · "+x.p.name+" มาให้ "+m.name+" เริ่ม "+fmtD(x.ns));});}));
  form.querySelectorAll("[data-gfj]").forEach(b=>b.addEventListener("click",()=>{close();setTimeout(()=>openEdJob(null,{editorId:as,start:gs}),50);}));
}
function openPartAs(pid,k){
  const p=project(pid),o=orderOf(pid);if(!p||!o)return;const e=o.editor||{},v=e[k]||{},mn=member(e.assignee),P0=SPLIT[k];
  const body='<p class="full" style="margin:0"><b>'+esc(p.name)+'</b> · '+P0.l+' <span class="num">'+(v.start?fmtD(v.start)+(v.due&&v.due!==v.start?" – "+fmtD(v.due):""):"ยังไม่มีวันที่")+'</span>'+(v.text?' · '+esc(v.text):"")+'</p>'+
    '<p class="full none" style="margin:0;font-size:12px">คนตัดหลัก: '+esc(mn?mn.name:"ยังไม่ระบุ")+' · '+P0.sh+' เริ่ม'+P0.after+'</p>'+
    '<div class="field full"><label>Editor ที่ทำ '+P0.sh+'</label><select name="as" id="olEd"></select><label class="chk"><input type="checkbox" id="olHide" checked> ซ่อนคนที่คิวชน</label><div id="olNote"></div></div>';
  openDialog("เปลี่ยนคนทำ"+P0.l,body,fd=>{const as=fd.get("as")||"";return patchDoc("orders",pid,{editor:{[k]:{as:as===e.assignee?"":as}}});});
  const sel=$("#olEd");sel.innerHTML='<option value="'+esc(v.as||"")+'"></option>';sel.value=v.as||"";wireEdPicker(sel,()=>({s:v.start,d:v.due||v.start}),{kind:k,id:pid},$("#olNote"),$("#olHide"),"คนเดียวกับคนตัดหลัก"+(mn?" ("+mn.name+")":""));
}
function openEdJob(j,preset){
  const isNew=!j,j0=j||null,newId=uid(),now=new Date().toISOString();j=j||{start:todayISO(),days:1,s:"todo",...(preset||{})};
  const body=f("ชื่องาน *",'<input name="title" maxlength="120" value="'+esc(j.title)+'" placeholder="เช่น ตัดคลิปงานอีเวนต์, ตัด Reel ลูกค้า">',true)+
    f("วันเริ่ม",'<input type="date" name="start" id="jS" value="'+esc(j.start)+'">')+
    f("จำนวนวันทำงาน",'<select name="days" id="jD">'+opts([1,2,3,4,5].map(n=>({v:n,l:n+" วัน"})),j.days||1)+'</select>')+
    '<p class="full" id="jRange" style="margin:0;font-size:13px;color:var(--muted)"></p>'+
    '<div class="field full"><label>Editor</label><select name="editorId" id="jEd"></select><label class="chk"><input type="checkbox" id="jHide" checked> ซ่อนคนที่คิวชน</label><div id="jNote"></div></div>'+
    f("ผูกกับโปรเจกต์ (ไม่บังคับ · ถ้าเลือก งานนี้จะขึ้นในโปรเจกต์นั้นเอง)",'<select name="projectId">'+opts([{v:"",l:"— งานแยก ไม่ผูกโปรเจกต์ —"}].concat(sortProjects(S.projects).map(p=>({v:p.id,l:p.name}))),j.projectId)+'</select>')+
    f("สถานะ",'<select name="s">'+opts(ST3.map(x=>({v:x.k,l:x.l})),j.s||"todo")+'</select>')+
    f("หมายเหตุ / Brief",'<textarea name="note" maxlength="1500">'+esc(j.note)+'</textarea>',true);
  const read=fd=>({title:String(fd.get("title")||"").trim(),start:fd.get("start")||"",days:Number(fd.get("days"))||1,editorId:fd.get("editorId")||"",projectId:fd.get("projectId")||"",s:fd.get("s")||"todo",note:String(fd.get("note")||"")});
  openDialog(isNew?"เพิ่มงานตัดพิเศษ":"งานตัดพิเศษ",body,(fd,ctl)=>{const rec=read(fd);if(!rec.title)return "กรุณาใส่ชื่องาน";if(!rec.start)return "กรุณาเลือกวันเริ่ม";
    return saveJob({id:j.id||newId,...rec,...(isNew?{createdAt:now}:{})},{base:j0,initial:read(ctl.first),force:ctl.force});
  },isNew?null:()=>remove("edjobs",j.id));
  const sel=$("#jEd");sel.innerHTML=opts([{v:j.editorId||"",l:""}],j.editorId||"");sel.value=j.editorId||"";
  const range=()=>{const st=$("#jS").value;if(!st)return null;const s0=nextWork(st,holSet());return {s:s0,d:jobDue(s0,Number($("#jD").value)||1)};};
  const ref=wireEdPicker(sel,range,isNew?null:{kind:"job",id:j.id},$("#jNote"),$("#jHide"));
  const showR=()=>{const r=range();$("#jRange").innerHTML=r?'ช่วงงาน: <b class="num" style="color:var(--ink)">'+fmtD(r.s)+(r.d!==r.s?" – "+fmtD(r.d):"")+'</b> (ไม่นับเสาร์-อาทิตย์/วันหยุด)':"";ref();};
  ["#jS","#jD"].forEach(id=>{$(id).addEventListener("change",showR);$(id).addEventListener("input",showR);});showR();
  if(!canWrite)sel.disabled=true;
}
function openEpisode(ep){
  const isNew=!ep,ep0=ep||null,newId=uid(),now=new Date().toISOString();const projId=ep?ep.projectId:"";
  const nums=S.episodes.filter(e=>e.projectId===projId).map(e=>Number(e.no)||0);
  ep=ep||{projectId:projId,no:(nums.length?Math.max(...nums):0)+1,steps:{}};
  const ck=STEP_GROUPS.map(g=>{const tm=team(g.team);return '<div class="ck" style="--tc:'+tm.c+'"><b>'+esc(tm.label)+'</b>'+g.steps.map(x=>'<div class="ck-row"><span>'+esc(x[1])+'</span><select name="st_'+x[0]+'" aria-label="'+esc(tm.label+" "+x[1])+'">'+STEP_ST.map(o=>'<option value="'+o.k+'"'+(stOf(ep,x[0])===o.k?" selected":"")+'>'+o.l+'</option>').join("")+'</select></div>').join("")+'</div>';}).join("");
  const body=f("โปรเจกต์",'<select name="projectId">'+opts(S.projects.map(p=>({v:p.id,l:(p.code?p.code+" · ":"")+p.name})),ep.projectId)+'</select>',true)+
    f("EP. ที่",'<input type="number" name="no" min="0" max="9999" value="'+esc(ep.no)+'">')+
    f("ประเภทเทป",'<select name="tapeType">'+opts(TAPE.map(x=>({v:x.k,l:x.l})),epTape(ep)||"normal")+'</select>')+
    f("วันถ่ายทำ",'<input type="date" name="shootDate" value="'+esc(ep.shootDate)+'">')+
    f("วันออกอากาศ",'<input type="date" name="airDate" value="'+esc(ep.airDate)+'">')+
    f("ชื่อเทป / แขกรับเชิญ",'<input name="title" maxlength="140" value="'+esc(ep.title)+'" placeholder="เช่น แขก: คุณ…">',true)+
    f("ลิงก์ไฟล์ / โฟลเดอร์งาน",'<input type="url" name="link" value="'+esc(ep.link)+'" placeholder="https://drive.google.com/…">'+(ep.link&&/^https?:\/\//.test(ep.link)?'<a href="'+esc(ep.link)+'" target="_blank" rel="noopener" style="font-size:12px">เปิดลิงก์ ↗</a>':""),true)+
    (isNew?"":(()=>{const L=S.tasks.filter(t=>t.episodeId===ep.id);return '<div class="field full"><label>งานที่ผูกกับเทปนี้ ('+L.length+')</label><div class="rows" style="border:1px solid var(--line);border-radius:8px;padding:2px 8px">'+(L.length?L.map(t=>'<div class="row" data-reltask="'+esc(t.id)+'" tabindex="0">'+chip(t.team)+'<div class="t"><div>'+esc(t.title)+'</div><small>'+esc((member(t.assigneeId)||{}).name||"ยังไม่มอบหมาย")+' · '+status(t.status).l+'</small></div>'+duePill(t)+'</div>').join(""):'<div class="empty">ยังไม่มีงาน</div>')+'</div></div>';})())+
    '<div class="field full"><label>ขั้นตอนงาน</label>'+ck+'</div>'+
    f("หมายเหตุ / Comment",'<textarea name="note" maxlength="3000">'+esc(ep.note)+'</textarea>',true);
  const read=fd=>{const steps={};ALL_STEPS.forEach(x=>{const v=fd.get("st_"+x.key)||"todo",old=ep.steps&&ep.steps[x.key];steps[x.key]=(old&&old.s===v)?{...old}:{s:v,at:now};});
    return {projectId:fd.get("projectId"),no:Number(fd.get("no"))||0,tapeType:fd.get("tapeType")||"normal",shootDate:fd.get("shootDate")||"",airDate:fd.get("airDate")||"",title:String(fd.get("title")||"").trim(),link:String(fd.get("link")||"").trim(),note:String(fd.get("note")||""),steps};};
  openDialog(isNew?"เพิ่มเทป":"EP."+ep.no+(ep.title?" · "+ep.title:""),body,(fd,ctl)=>{const rec=read(fd);if(!rec.projectId)return "กรุณาเลือกโปรเจกต์";
    return save("episodes",{id:ep.id||newId,...rec,...(isNew?{createdAt:now}:{})},{base:ep0,initial:read(ctl.first),force:ctl.force});
  },isNew?null:()=>remove("episodes",ep.id));
  form.querySelectorAll("[data-reltask]").forEach(r=>r.addEventListener("click",()=>openTask(S.tasks.find(x=>x.id===r.dataset.reltask))));
}
function openTabSort(){
  let o=TAB_ORDER.slice();
  const draw=()=>{const box=$("#ordBox");box.innerHTML=o.map((k,i)=>'<div class="ord-row"><span class="n">'+(i+1)+'</span><b>'+TAB_LABEL[k]+'</b><button type="button" class="btn sm" data-up="'+i+'"'+(i===0?" disabled":"")+' aria-label="เลื่อน '+TAB_LABEL[k]+' ขึ้น">↑</button><button type="button" class="btn sm" data-dn="'+i+'"'+(i===o.length-1?" disabled":"")+' aria-label="เลื่อน '+TAB_LABEL[k]+' ลง">↓</button></div>').join("");
    box.querySelectorAll("[data-up]").forEach(b=>b.addEventListener("click",()=>{const i=+b.dataset.up;[o[i-1],o[i]]=[o[i],o[i-1]];draw();box.querySelector('[data-up="'+(i-1)+'"]')?.focus();}));
    box.querySelectorAll("[data-dn]").forEach(b=>b.addEventListener("click",()=>{const i=+b.dataset.dn;[o[i+1],o[i]]=[o[i],o[i+1]];draw();box.querySelector('[data-dn="'+(i+1)+'"]')?.focus();}));};
  const was=canWrite;canWrite=true; // ordering is personal, always editable
  openDialog("จัดเรียงแท็บ",'<p class="full" style="margin:0;color:var(--muted);font-size:13px">แท็บแรกจะเป็นหน้าที่เปิดขึ้นมาก่อน ลำดับนี้บันทึกเฉพาะของคุณ คนอื่นในทีมไม่เปลี่ยนตาม บนคอมพิวเตอร์ลากแท็บด้านบนเพื่อย้ายได้เลย</p><div class="ord full" id="ordBox"></div><div class="full"><button type="button" class="btn sm" id="ordReset">กลับเป็นค่าเริ่มต้น</button></div>',()=>setTabOrder(o));
  canWrite=was;
  draw();$("#ordReset").addEventListener("click",()=>{o=VIEWS.slice();draw();});
}
  changed(); store.start();
  const tick = setInterval(render, 60000); // "อีก 2 วัน" and today's column move on at midnight
  return () => { dead = true; dropFonts(); clearInterval(tick); clearTimeout(toastT); modeWatch.disconnect(); life.abort(); store.dispose(); if (dlg.open) dlg.close(); SR.innerHTML = ""; };
}

const ICON = "data:image/svg+xml," + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24"><rect width="24" height="24" rx="6" fill="#151821"/><circle cx="12" cy="12" r="5" fill="#F2C230"/></svg>');

export function apply(ctx) {
  const React = ctx.react;
  function BlackDotPage() {
    const ref = React.useRef(null);
    React.useEffect(() => mountBoard(ref.current, ctx.relay), []);
    return React.createElement("div", { ref, style: { width: "100%", height: "100%", minWidth: 0, minHeight: 0, flex: "1 1 auto" } });
  }
  // `primary` pages are listed in the sidebar's Plugins card.
  ctx.pages.register({ id: "board", title: "BLACK DOT", primary: true, layout: "workspace", icon: ICON, component: BlackDotPage });
}
