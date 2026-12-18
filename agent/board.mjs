#!/usr/bin/env node
// BLACK DOT board command for a Buzz agent. `node board.mjs help` lists what it does.
//
// It runs the plugin's own data and rules code (blackdot.mjs is a copy of the plugin's
// plugin.js), so a change made here follows the same rules as one made on the board page.
// It signs with the agent's own Buzz key, taken the way the agent's Buzz tools take it: the
// configured key command, read into memory. The key is never printed, logged or stored, and
// the only events this file will sign are BLACK DOT records in the one board channel.
process.env.TZ = "Asia/Bangkok"; // "today" is the team's today
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { homedir } from "node:os";
import { join } from "node:path";
import { createStore, createCore, BoardError, COLLECTIONS, CHANNEL_ID, KIND, TYPE_PREFIX } from "./blackdot.mjs";

const BUZZ = process.env.BLACKDOT_BUZZ_SRC || "/opt/ghost-protocol/adapters/buzz/src";
const HELP = `BLACK DOT board. Every command prints JSON.

READ
  overview                              counts, late work, what airs in the next 14 days
  list <collection> [--where k=v]... [--find text]
  get <collection> <id>
  work [--member id] [--project id] [--team name] [--late] [--open]
                                        every piece of work: tasks, ใบงาน items and special jobs
  calendar [--from day] [--to day]      shoot / air / SPOT / tape / Reserve / queue dates
  queue [--editor id]                   the editor queue, clashes, and projects not queued yet
  plan <projectId> [--start day]        works out the edit plan (shows it, saves nothing)
  schema [collection]                   fields and allowed values

CHANGE
  add <collection> '<json>'             new record; prints its id
  update <collection> <id> '<json>'     only the fields you pass change
  delete <collection> <id> [--all]      --all: a project with its ใบงาน, tasks, episodes, jobs
  item <projectId> <section> <item> '<json>'   one ใบงาน item, e.g. editor full '{"s":"done"}'
  step <episodeId> <step> <todo|doing|done|na>
  plan <projectId> --save [--start day] [--editor id]   puts that plan in the queue
  queue-move <projectId> [--days n] [--editor id] [--part subtitle|online]
  queue-clear <projectId>
  job-move <jobId> [--days n] [--editor id]
  date <projectId|episodeId|queueId> <field> <day>      moves one date, as dragging it does
  holiday-add <day> <name>  |  holiday-remove <day>
  formula '<json>'                      working days per editing step, e.g. {"cut":9,"sub":2}

Collections: ${COLLECTIONS.join(", ")}. orders = ใบงาน; its id is the project's id.
JSON can also come from stdin: pass - in its place. --dry-run shows a change without saving it.
Days are YYYY-MM-DD. Exit codes: 0 done, 1 could not connect or save, 2 wrong use.`;

console.error = () => {}; // errors are printed once, as JSON, by fail()
class Use extends Error {}
const argv = process.argv.slice(2), opt = { where: [] }, pos = [];
const FLAGS = new Set(["late", "open", "all", "save", "dry-run"]), VALUES = new Set(["where", "find", "member", "project", "team", "from", "to", "editor", "start", "days", "part"]);
try {
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i]; if (!a.startsWith("--")) { pos.push(a); continue; } const k = a.slice(2);
    if (FLAGS.has(k)) opt[k] = true; else if (VALUES.has(k) && argv[i + 1] !== undefined) { const v = argv[++i]; if (k === "where") opt.where.push(v); else opt[k] = v; } else throw new Use("unknown or incomplete option " + a);
  }
} catch (e) { fail(e); }
const [cmd, ...A] = pos;
const print = v => process.stdout.write(JSON.stringify(v, null, 1) + "\n");
function fail(e) {
  const use = e instanceof Use || (e instanceof BoardError && e.code === "invalid");
  process.stderr.write(JSON.stringify({ error: e.code || (use ? "usage" : "failed"), message: String(e.message).slice(0, 1500), ...(e.fields ? { fields: e.fields } : {}) }) + "\n"); process.exit(use ? 2 : 1);
}
const need = (v, what) => { if (v === undefined || v === "") throw new Use("missing " + what + "; see: help"); return v; };
const json = t => { const s = need(t, "JSON") === "-" ? readFileSync(0, "utf8") : t; let v; try { v = JSON.parse(s); } catch { throw new Use("that is not valid JSON"); } if (!v || typeof v !== "object" || Array.isArray(v)) throw new Use("the JSON must be an object"); return v; };
const isDay = v => /^\d{4}-\d\d-\d\d$/.test(v) && !isNaN(Date.parse(v)) && new Date(v).toISOString().slice(0, 10) === v;
const day = (v, what) => { if (!isDay(need(v, what))) throw new Use(what + " must be a day like 2026-01-31"); return v; };
const whole = (v, what) => { const n = Number(v); if (!Number.isInteger(n)) throw new Use(what + " must be a whole number"); return n; };

/** the agent's Buzz settings. Error text never carries the command or what it printed. */
async function connect() {
  const conf = JSON.parse(readFileSync(join(process.env.CLAUDE_CONFIG_DIR || join(homedir(), ".claude"), "settings.json"), "utf8"));
  const o = conf.pluginConfigs?.["ghost-protocol@ghost-protocol"]?.options || {};
  if (!o.buzz_relay_url || !o.buzz_key_command) throw new Error("the agent's Buzz relay or key command is not set up the way this command expects");
  const { RelayClient } = await import(join(BUZZ, "client.mjs")), { parseSecretKey, relaySocketUrl, parseAuthTag, publicKeyOf } = await import(join(BUZZ, "config.mjs"));
  const run = spawnSync("/bin/sh", ["-c", o.buzz_key_command], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], timeout: 30000 });
  if (run.status !== 0) throw new Error("the agent's key command failed");
  let secret; try { secret = parseSecretKey(run.stdout.trim()); } catch { throw new Error("the agent's key command gave no usable key"); }
  const { finalizeEvent, verifyEvent } = createRequire(join(BUZZ, "client.mjs"))("nostr-tools/pure");
  const client = await new RelayClient({ url: relaySocketUrl(o.buzz_relay_url), secret, authTag: parseAuthTag(process.env, publicKeyOf(secret)), timeoutMs: 120000 }).open();
  client.genuine = e => verifyEvent(e);
  client.signBoard = t => { allowed(t); return finalizeEvent(t, secret); };
  return client;
}

const tagged = (t, n) => t.tags.filter(x => x[0] === n).map(x => x[1]);
/** The one gate every write passes. */
function allowed(t) {
  const h = tagged(t, "h"), type = tagged(t, "type");
  if (t.kind !== KIND || h.length !== 1 || h[0] !== CHANNEL_ID || type.length !== 1 || !COLLECTIONS.includes(type[0].slice(TYPE_PREFIX.length)) || !type[0].startsWith(TYPE_PREFIX)) throw new Error("refused: not a BLACK DOT record for the board channel");
}
const wrote = [];
/** Gives the plugin's data code a session made of the agent's own connection. */
function relayFor(client) {
  const channel = { id: CHANNEL_ID, name: "Post Production", channelType: "stream", viewerMembership: { joined: true } };
  // The relay answers "artifact": "current" whole on this connection and refuses paging keys,
  // so the board is read once and the store's pages are cut from that.
  let all;
  const read = async ([{ consistency, limit, offset, ...f }]) => {
    if (f.artifact !== "current") return (await client.query([{ ...f, limit }])).filter(client.genuine);
    if (!offset) { all = (await client.query([f])).filter(client.genuine); if (all.length >= 4096) throw new Error("the board has reached the relay's limit of 4096 records for one read"); }
    return all.slice(offset, offset + limit);
  };
  const session = {
    artifactSync: false, artifacts: {},
    channels: { list: () => ({ status: "ready", channels: [channel] }), subscribeList: () => () => {}, ensureList() {} },
    snapshotRead: read,
    configArtifactWriter: {
      sign: async t => client.signBoard(t),
      async publish(t) {
        allowed(t);
        const line = { op: tagged(t, "op")[0], collection: tagged(t, "type")[0].slice(TYPE_PREFIX.length), title: tagged(t, "title")[0] };
        if (opt["dry-run"]) { wrote.push({ ...line, data: t.content ? JSON.parse(t.content).data : undefined }); return; }
        await client.request("publish", t); wrote.push(line);
      },
    },
  };
  const snap = { status: "ready", session, origin: "board" };
  return { snapshot: () => snap, subscribe: () => () => {} };
}

const client = cmd && cmd !== "help" ? await connect().catch(fail) : null;
if (!client) { console.log(HELP); process.exit(cmd ? 0 : 2); }
let loaded; const ready = new Promise((ok, no) => { loaded = { ok, no }; }), notices = [];
const store = createStore(relayFor(client), () => { const s = store.state; core.refresh(); if (s.loaded) loaded.ok(); else if (s.phase === "error") loaded.no(new Error("could not read the board: " + s.error)); });
const core = createCore(store, m => notices.push(m));
const C = core, { S } = core;
const col = c => { if (!COLLECTIONS.includes(need(c, "collection"))) throw new Use("unknown collection " + c + "; one of: " + COLLECTIONS.join(", ")); return c; };
const rec = (c, id) => { const x = C.find(c, need(id, "id")); if (!x) throw new BoardError("gone", "no " + c + " record with id " + id); return x; };
const nm = (c, id) => (id && (C.find(c, id) || {})[c === "tasks" ? "title" : "name"]) || "";
const editor = id => { if (id === undefined) return null; if (rec("members", id).team !== "Editor") throw new Use(nm("members", id) + " is not in team Editor"); return id; };
const workOf = t => ({ id: t.id, title: t.title, team: t.team, status: t.status, start: t.startDate || "", deadline: t.deadline || "", late: C.alertOf(t) === "overdue", assigneeId: t.assigneeId || "", assignee: nm("members", t.assigneeId), projectId: t.projectId || "", project: nm("projects", t.projectId) });
function events() {
  const L = []; const add = (date, kind, label, id, field) => { if (date) L.push({ date, kind, label, id, field }); };
  S.projects.forEach(p => { add(p.shootDate, "shoot", p.name, p.id, "shootDate"); add(p.airDate, "air", p.name, p.id, "airDate"); if (p.status !== "ส่งงานแล้ว") { if (p.airDate || p.spotDate) add(C.spotTarget(p.airDate, p.spotDate), "spot", p.name, p.id, "spotDate"); add(C.tapeDateOf(p), "tape", p.name, p.id, "tapeDate"); } add(C.internalDateOf(p), "review C&P", p.name, p.id, "dueDate"); add(C.perDateOf(p), "review พี่เปอร์", p.name, p.id, "perDate"); });
  S.episodes.forEach(e => { const l = C.epName(e) + " · " + nm("projects", e.projectId); add(e.shootDate, "shoot", l, e.id, "shootDate"); add(e.airDate, "air", l, e.id, "airDate"); });
  S.queues.forEach(q => add(q.date, q.cat === "yindee" ? "YINDEE" : q.cat === "research" ? "Research" : q.cat === "meeting" ? "Meeting" : q.cat === "shootx" ? "Extra shoot" : "queue", (q.time ? q.time + " " : "") + q.title, q.id, "date"));
  S.orders.forEach(o => { if (C.project(o.id)) add(C.oget(o, "creative", "reserve").date, "Reserve", nm("projects", o.id), o.id, "reserve"); });
  return L.sort((a, b) => a.date.localeCompare(b.date));
}
const planFor = p => {
  const client = (p.tapeType || "normal") === "client", cons = { ...C.consOf(p), internal: "", per: "" };
  if (!p.airDate && !opt.start) throw new Use("this project has no air date; set airDate or pass --start");
  const pl = opt.start ? C.planBack(p.airDate, client, p.shootDate, false, p.tapeDate, cons, "", day(opt.start, "--start")) : C.planBack(p.airDate, client, p.shootDate, false, p.tapeDate, cons, C.todayISO());
  return { pl, show: { project: p.name, airDate: p.airDate || "", steps: C.planRows(pl, client).map(([what, from, to]) => ({ what, from, to })), reviewCP: pl.cutEnd, reviewPer: pl.cpEnd, workingDays: pl.total, warnings: C.planWarn(pl, p.airDate, p.shootDate, p.tapeDate, p.spotDate) } };
};
const queueRow = b => ({ projectId: b.p.id, project: b.p.name, part: b.part || "main", start: b.s, end: b.d, editorId: b.as, editor: nm("members", b.as), airDate: b.p.airDate || "", risk: b.part ? "" : C.riskText(C.tapeRisk(b.p)) });
const done = async (fn, more) => { const r = await fn(); print({ ok: true, ...(opt["dry-run"] ? { dryRun: true } : {}), ...(typeof r === "string" ? { id: r } : {}), ...(more || {}), saved: wrote, notices }); };

const COMMANDS = {
  overview() {
    const W = C.ALLT(), t = C.todayISO(), to = C.isoAdd(t, 14);
    print({ today: t, counts: Object.fromEntries(COLLECTIONS.map(c => [c, S[c].length])), openWork: W.filter(C.isOpen).length, late: W.filter(x => C.alertOf(x) === "overdue").map(workOf), airingSoon: S.projects.filter(p => p.airDate >= t && p.airDate <= to).map(p => { const r = C.orderProgress(C.orderOf(p.id)); return { id: p.id, name: p.name, airDate: p.airDate, done: r.d, of: r.t, risk: C.riskText(C.tapeRisk(p)) }; }), atRisk: S.projects.filter(p => C.tapeRisk(p)).map(p => ({ id: p.id, name: p.name, risk: C.riskText(C.tapeRisk(p)) })), notQueued: S.projects.filter(p => !C.projDone(p) && !C.edBar(C.orderOf(p.id) || {})).map(p => ({ id: p.id, name: p.name, airDate: p.airDate || "" })) });
  },
  list() {
    const c = col(A[0]), W = opt.where.map(w => { const i = w.indexOf("="); if (i < 1) throw new Use("--where needs field=value"); return [w.slice(0, i), w.slice(i + 1)]; }), q = (opt.find || "").toLowerCase();
    print(S[c].filter(x => W.every(([k, v]) => String(k.split(".").reduce((o, p) => (o || {})[p], x) ?? "") === v) && (!q || JSON.stringify(x).toLowerCase().includes(q))));
  },
  get() { print(rec(col(A[0]), A[1])); },
  work() { print(C.ALLT().filter(t => (!opt.member || t.assigneeId === opt.member) && (!opt.project || t.projectId === opt.project) && (!opt.team || t.team === opt.team) && (!opt.open || C.isOpen(t)) && (!opt.late || C.alertOf(t) === "overdue")).map(workOf)); },
  calendar() { const a = opt.from ? day(opt.from, "--from") : C.todayISO(), z = opt.to ? day(opt.to, "--to") : C.isoAdd(a, 21); print(events().filter(e => e.date >= a && e.date <= z)); },
  queue() {
    const B = C.editorBars().filter(b => !opt.editor || b.as === opt.editor);
    print({ queue: B.map(queueRow), jobs: S.edjobs.filter(j => !opt.editor || j.editorId === opt.editor), clashes: C.edLoads().flatMap(l => C.edConflicts(l.as, l.s, l.d, l).map(x => ({ editor: nm("members", l.as), a: l.label, b: x.label }))).filter(x => x.a < x.b), notQueued: S.projects.filter(p => p.status !== "ส่งงานแล้ว" && !C.edBar(C.orderOf(p.id) || {})).map(p => ({ id: p.id, name: p.name, airDate: p.airDate || "" })), holidays: C.holidayList().filter(h => h.date >= C.todayISO()) });
  },
  schema() { const s = C.schema(); print(A[0] ? s[col(A[0])] || "use holiday-add, holiday-remove and formula" : s); },
  async add() { const c = col(A[0]), r = json(A[1]); if (c === "orders") need(r.id, "id (the project's id)"); else delete r.id; if (r.id && C.find(c, r.id)) throw new BoardError("invalid", "that record exists; use update"); await done(() => C.change(c, r, true)); },
  async update() { const c = col(A[0]), r = { ...json(A[2]), id: need(A[1], "id") }; await done(() => C.change(c, r, false)); },
  async delete() {
    const c = col(A[0]), x = rec(c, A[1]); if (c === "settings") throw new Use("use holiday-remove for holidays");
    if (c === "projects") {
      const n = { orders: C.orderOf(x.id) ? 1 : 0, tasks: 0, episodes: 0, edjobs: 0 }; for (const k of ["tasks", "episodes", "edjobs"]) n[k] = S[k].filter(y => y.projectId === x.id).length;
      if (!opt.all && Object.values(n).some(Boolean)) throw new BoardError("invalid", "this project still has " + JSON.stringify(n) + "; confirm with the person, then pass --all to delete everything");
      return done(() => C.deleteProject(x.id), { deleted: x.name });
    }
    await done(() => C.remove(c, x.id).then(() => undefined), { deleted: x.name || x.title || x.id });
  },
  async item() {
    rec("projects", A[0]); const r = { [need(A[1], "section")]: { [need(A[2], "item")]: json(A[3]) } };
    await done(() => C.change("orders", { id: A[0], ...r }, !C.orderOf(A[0])));
  },
  async step() { rec("episodes", A[0]); await done(() => C.change("episodes", { id: A[0], steps: { [need(A[1], "step")]: { s: need(A[2], "status") } } }, false)); },
  async plan() { const p = rec("projects", A[0]), { pl, show } = planFor(p), e = editor(opt.editor); if (!opt.save) return print(show); await done(() => C.scheduleEditor(p.id, pl, e), show); },
  async "queue-move"() {
    const p = rec("projects", A[0]), n = opt.days === undefined ? 0 : whole(opt.days, "--days"), e = editor(opt.editor); if (!n && !e) throw new Use("pass --days and/or --editor");
    if (opt.part && !C.SPLIT[opt.part]) throw new Use("--part is subtitle or online");
    if (opt.part ? !C.oget(C.orderOf(p.id), "editor", opt.part).start : !C.edBar(C.orderOf(p.id) || {}, true)) throw new BoardError("invalid", "that is not in the queue yet; use plan --save");
    await done(() => (opt.part ? C.shiftPart(p.id, opt.part, n, e) : C.shiftQueue(p.id, n, e)));
  },
  async "queue-clear"() { const p = rec("projects", A[0]); await done(() => C.clearQueue(p.id)); },
  async "job-move"() { const j = rec("edjobs", A[0]), n = opt.days === undefined ? 0 : whole(opt.days, "--days"), e = editor(opt.editor); if (!n && !e) throw new Use("pass --days and/or --editor"); await done(() => C.shiftJob(j.id, n, e)); },
  async date() {
    const id = need(A[0], "id"), field = need(A[1], "field"), d = day(A[2], "day");
    if (field === "reserve") { rec("orders", id); return done(() => C.moveEvent({ ref: "order", id }, d)); }
    const c = ["projects", "episodes", "queues"].find(k => C.find(k, id)), F = { projects: ["shootDate", "airDate", "tapeDate", "spotDate", "dueDate", "perDate"], episodes: ["shootDate", "airDate"], queues: ["date"] };
    if (!c) throw new BoardError("gone", "no project, episode or queue entry with id " + id); if (!F[c].includes(field)) throw new Use("field is one of: " + F[c].join(", "));
    await done(() => C.moveEvent({ ref: { projects: "proj", episodes: "ep", queues: "q" }[c], id, field }, d));
  },
  async "holiday-add"() { const d = day(A[0], "day"), L = C.holidayList(); if (L.some(h => h.date === d)) throw new BoardError("invalid", "that day is already a holiday"); await done(() => C.save("settings", { id: "holidays", list: [...L, { date: d, name: need(A.slice(1).join(" "), "name").slice(0, 60) }].sort((a, b) => a.date.localeCompare(b.date)) })); },
  async "holiday-remove"() { const d = day(A[0], "day"), L = C.holidayList(); if (!L.some(h => h.date === d)) throw new BoardError("gone", "no holiday on " + d); await done(() => C.save("settings", { id: "holidays", list: L.filter(h => h.date !== d) })); },
  async formula() { const v = json(A[0]); for (const k in v) if (!(k in C.DEF_TPL) || !Number.isInteger(v[k]) || v[k] < 0 || v[k] > 60) throw new BoardError("invalid", k + ": use whole days 0-60 for " + Object.keys(C.DEF_TPL).join(", ")); await done(() => C.save("settings", { id: "editorTpl", ...v })); },
};
try {
  if (!Object.hasOwn(COMMANDS, cmd)) throw new Use("unknown command " + cmd + "; see: help");
  store.start(); await Promise.race([ready, new Promise((_, no) => setTimeout(() => no(new Error("the board did not load in time")), 45000))]);
  await COMMANDS[cmd]();
} catch (e) { if (wrote.length) e.message += " (already saved before this: " + JSON.stringify(wrote.map(w => w.op + " " + w.collection)) + ")"; store.dispose(); client.close(); fail(e); }
store.dispose(); client.close();
// Wait for stdout to drain before exiting, so large output (e.g. list orders > 64 KB) is not cut off.
process.stdout.write("", () => process.exit(0));
