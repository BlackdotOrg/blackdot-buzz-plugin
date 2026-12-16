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

## Buzz agents / เอเจนต์ใน Buzz

เอเจนต์ใน Buzz อ่านและแก้บอร์ดได้ด้วยคำสั่ง board ในโฟลเดอร์ `agent/` · A Buzz agent can read and change the board with the board command in `agent/`.

1. Add the agent to the **Post Production** channel so it can post there. / เพิ่มเอเจนต์เข้าช่อง Post Production
2. Ask the agent to run, in its own environment: / ให้เอเจนต์รันคำสั่งนี้

   ```
   curl -fsSL https://raw.githubusercontent.com/BlackdotOrg/blackdot-buzz-plugin/main/agent/install.sh | sh
   ```

3. Start a new session with the agent and ask, for example, "What's on the BLACK DOT board?"

The command signs with the agent's own Buzz key, only for BLACK DOT records in Post Production, and never prints the key. It can't upload images.
