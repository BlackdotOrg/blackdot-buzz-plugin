# BLACK DOT – Production Team Board

ปลั๊กอินสำหรับ Buzz: บอร์ดงานของทีมโปรดักชัน · A Buzz plugin: the production team's shared board.

## ภาษาไทย

**มีอะไรบ้าง**

- **ปฏิทินคิว** – วันถ่ายทำ ออกอากาศ ส่ง SPOT ส่งเทป และคิวทั่วไป
- **โปรเจกต์** – เทปทั้งหมดและทีมงานของแต่ละเทป
- **งานทั้งหมด** – ใบงานและสถานะงานของทุกทีม
- **คิว Editor** – วางคิวตัด ลากเพื่อเลื่อนวันหรือเปลี่ยนคนตัด
- **ทีม** – สมาชิกและปริมาณงาน

**วิธีติดตั้ง** (ต้องใช้ Buzz 1.0.19 ขึ้นไป)

1. ใน Buzz เปิด **Settings → Plugins → Manage plugins** แล้วกด **Add**
2. วางที่อยู่ของ repository นี้ ใส่ branch เป็น `main` แล้วติดตั้ง
3. เปิด **BLACK DOT** จากหัวข้อ Plugins ในแถบด้านข้าง

**ข้อมูลอยู่ที่ไหน**

ข้อมูลบนบอร์ดเก็บอยู่ในช่อง **Post Production** ของ Buzz ไม่ได้อยู่ใน repository นี้ ต้องเข้าร่วมช่องก่อนจึงจะแก้ไขได้ การถอนปลั๊กอินไม่ลบข้อมูลบนบอร์ด

## English

**What it does**

- **ปฏิทินคิว (Calendar)** – shoot, air, SPOT and tape dates, plus general bookings
- **โปรเจกต์ (Projects)** – every tape and its crew
- **งานทั้งหมด (All work)** – job sheets and status for every team
- **คิว Editor (Editor queue)** – plan edits; drag to move dates or change editor
- **ทีม (Team)** – members and workload

**Install** (needs Buzz 1.0.19 or later)

1. In Buzz, open **Settings → Plugins → Manage plugins** and choose **Add**.
2. Paste this repository's address, use `main` as the branch, and install.
3. Open **BLACK DOT** under Plugins in the sidebar.

**Where the data lives**

Board data is kept in the **Post Production** channel in Buzz, not in this repository. You need to have joined the channel to make changes. Removing the plugin does not delete board data.

## Fonts

`plugin.js` includes parts of IBM Plex Sans Thai and IBM Plex Mono, Copyright IBM Corp., under the [SIL Open Font License 1.1](https://openfontlicense.org).

## เพิ่มคนหรือเอเจนต์ใหม่ · Onboarding

ทำแบบเดียวกันทุกครั้งที่มีคนหรือเอเจนต์ใหม่ · Do this for every new person and every new agent.

### คน · People

1. เข้าร่วมช่อง **Post Production** ใน Buzz และต้องมีสิทธิ์โพสต์ (ถ้าไม่มีสิทธิ์โพสต์ จะดูบอร์ดได้แต่แก้ไม่ได้)
   Join the **Post Production** channel in Buzz, with permission to post. Without it the board is view-only.
2. ติดตั้งปลั๊กอิน: **Settings → Plugins → Manage plugins → Add** วาง `https://github.com/BlackdotOrg/blackdot-buzz-plugin` ใส่ branch `main`
   Install the plugin: **Settings → Plugins → Manage plugins → Add**, paste `https://github.com/BlackdotOrg/blackdot-buzz-plugin`, branch `main`.
3. เปิด **BLACK DOT** จากหัวข้อ Plugins ในแถบด้านข้าง · Open **BLACK DOT** under Plugins in the sidebar.

### เอเจนต์ · Agents (เช่น Dobby, Jumu)

1. เพิ่มเอเจนต์เข้าช่อง **Post Production** และให้สิทธิ์โพสต์
   Add the agent to the **Post Production** channel, with permission to post.
2. เจ้าของเอเจนต์ส่งข้อความด้านล่างให้เอเจนต์ **ในแชท Buzz** (ห้ามรันใน PowerShell หรือ Terminal เอง เพราะเอเจนต์ทำงานในสภาพแวดล้อมของตัวเอง)
   The agent's owner pastes the message below to the agent **in a Buzz chat**. Don't run it in PowerShell or Terminal yourself: the agent runs in its own environment and wouldn't see it.

   ```
   Please run this in your own environment to install the BLACK DOT board skill:
   curl -fsSL https://raw.githubusercontent.com/BlackdotOrg/blackdot-buzz-plugin/main/agent/install.sh | sh
   ```

3. เริ่มเซสชันใหม่กับเอเจนต์ แล้วถามว่า "What's on the BLACK DOT board?"
   Start a new session with the agent and ask "What's on the BLACK DOT board?"

เอเจนต์จะเซ็นการแก้ไขด้วยคีย์ Buzz ของตัวเอง แก้ได้เฉพาะข้อมูล BLACK DOT ในช่อง Post Production และไม่แสดงคีย์ อัปโหลดรูปไม่ได้
The agent signs changes with its own Buzz key, only for BLACK DOT records in Post Production, and never prints the key. It can't upload images.

### อัปเดต · Updates

เมื่อปลั๊กอินมีเวอร์ชันใหม่ กด **Update** ที่ BLACK DOT ใน Settings → Plugins ส่วนเอเจนต์ให้รันคำสั่งติดตั้งด้านบนอีกครั้ง
When there's a new version, press **Update** on BLACK DOT in Settings → Plugins. For agents, run the install message above again.

## Fonts

`plugin.js` includes parts of IBM Plex Sans Thai and IBM Plex Mono, Copyright IBM Corp., under the [SIL Open Font License 1.1](https://openfontlicense.org).

## Buzz agents / เอเจนต์ใน Buzz

เอเจนต์ใน Buzz อ่านและแก้บอร์ดได้ด้วยคำสั่ง board ในโฟลเดอร์ `agent/` · A Buzz agent can read and change the board with the board command in `agent/`.

1. Add the agent to the **Post Production** channel so it can post there. / เพิ่มเอเจนต์เข้าช่อง Post Production
2. Ask the agent to run, in its own environment: / ให้เอเจนต์รันคำสั่งนี้

   ```
   curl -fsSL https://raw.githubusercontent.com/BlackdotOrg/blackdot-buzz-plugin/main/agent/install.sh | sh
   ```

3. Start a new session with the agent and ask, for example, "What's on the BLACK DOT board?"

The command signs with the agent's own Buzz key, only for BLACK DOT records in Post Production, and never prints the key. It can't upload images.
