"""
SNAKE ARENA - SERVER
--------------------
Runs on a free cloud host (see SETUP.md). Players never run this file.

* Every room has exactly 16 snakes. Empty seats are filled with bots.
* When a real player joins, one bot leaves and the player takes the seat.
* When a player leaves, a bot takes the seat back.
* If a room already holds 16 real players, a new room opens automatically.
* Every snake in a room has a different colour (16 colours, 16 seats).

MODES (each player picks one in the game lobby):
* noob   : 1 health, 0 damage
* normal : normal health and damage
* god    : infinite health, infinite damage
Bots only exist in normal rooms. Noob and God players share a separate room without bots.
"""
import asyncio
import hmac
import json
import math
import os
import random
import time
import traceback

try:
    from aiohttp import web, WSMsgType
except ImportError:  # lets the game logic be tested without aiohttp
    web = None
    WSMsgType = None

# ---------------- settings ----------------
W = H = 2400            # world size
ROOM_SIZE = 16
NUM_COLORS = 16         # must match the palette in client.py
SEGS = 8                # body length (head not counted)
GAP = 22                # distance between body parts
HEAD_R = 16
BODY_R = 13
SPEED = 170.0
TURN = 4.5              # radians per second
MAX_HP = 100
BULLET_SPEED = 520.0
BULLET_LIFE = 1.0
BULLET_DMG = 8
FIRE_CD = 0.45
RESPAWN = 3.0
INVULN = 2.0
STREAK_AT = 10          # kills in a row to get a killstreak
STREAK_BONUS = 5        # kills you get for killing a streak holder
BOT_FIRE_SLOW = 2.0      # bots shoot this many times slower than players
BOT_AIM_TOL = 0.10      # how well a bot must aim before shooting (smaller = easier bots)
MODES = ("noob", "normal", "god")
# Secret PIN for God / Noob mode and the Stats box. Set it on Render (Environment -> MODE_PIN).
# If it is not set, nobody can use God / Noob mode.
MODE_PIN = os.environ.get("MODE_PIN", "")


def pin_ok(pin):
    return bool(MODE_PIN) and isinstance(pin, str) and hmac.compare_digest(pin.encode(), MODE_PIN.encode())
TICK = 1 / 20
VIEW = 800              # only send things this close to the player

BOT_NAMES = [
    "Viper", "Mamba", "Cobra", "Python", "Rattler", "Sidewinder", "Taipan",
    "Adder", "Boa", "Anaconda", "Asp", "Krait", "Slither", "Fang", "Venom",
    "Hissy", "Noodle", "Zigzag", "Coil", "Scales", "Danger", "Shadow",
    "Blaze", "Ninja", "Rocket", "Turbo", "Storm", "Ghost", "Pixel", "Joker",
]


def angdiff(a, b):
    """shortest signed angle from a to b"""
    return (b - a + math.pi) % (2 * math.pi) - math.pi


class Player:
    mode = "normal"          # bots are always normal

    def __init__(self, pid, name, color, ws=None, spawn=None):
        self.id = pid
        self.name = name
        self.color = color
        self.ws = ws
        self.is_bot = ws is None
        self.kills = 0
        self.deaths = 0
        self.streak = 0
        self.power = 0.0
        self.target = 0.0
        self.fire = False
        self.cd = 0.0
        self.skill = random.uniform(0.25, 0.75)
        self.wob = random.uniform(0, 6.28)
        self.killed_by = ""
        self.respawn = 0.0
        self.do_spawn(spawn or (random.uniform(300, W - 300), random.uniform(300, H - 300)))

    def do_spawn(self, pos):
        self.x, self.y = pos
        self.ang = random.uniform(-math.pi, math.pi)
        self.target = self.ang
        self.segs = [[self.x - math.cos(self.ang) * GAP * (i + 1),
                      self.y - math.sin(self.ang) * GAP * (i + 1)] for i in range(SEGS)]
        self.hp = 1 if self.mode == "noob" else MAX_HP
        self.alive = True
        self.invuln = INVULN
        self.respawn = 0.0


class Room:
    def __init__(self, num, mode="normal"):
        self.num = num
        self.mode = mode          # "normal" (with bots) or "special" (noob + god, no bots)
        self.humans = {}
        self.bots = {}
        self.bullets = []
        self.next_id = 1
        self.task = None
        self.lb_dirty = True
        self.lb_timer = 0.0
        self.fill()

    # ---- seats ----
    def players(self):
        return list(self.humans.values()) + list(self.bots.values())

    def free_colors(self):
        used = {p.color for p in self.players()}
        return [c for c in range(NUM_COLORS) if c not in used]

    def find(self, pid):
        return self.humans.get(pid) or self.bots.get(pid)

    def spawn_point(self):
        others = [p for p in self.players() if p.alive]
        best, best_d = None, -1
        for _ in range(8):
            pt = (random.uniform(250, W - 250), random.uniform(250, H - 250))
            d = min([(p.x - pt[0]) ** 2 + (p.y - pt[1]) ** 2 for p in others] or [1e9])
            if d > best_d:
                best, best_d = pt, d
        return best

    def add_bot(self):
        free = self.free_colors()
        if not free:
            return
        taken = {p.name for p in self.players()}
        names = [n for n in BOT_NAMES if n not in taken] or BOT_NAMES
        bot = Player(self.next_id, random.choice(names), random.choice(free), spawn=self.spawn_point())
        self.next_id += 1
        self.bots[bot.id] = bot

    def fill(self):
        if self.mode != "normal":     # bots only in normal mode
            return
        while len(self.players()) < ROOM_SIZE:
            before = len(self.players())
            self.add_bot()
            if len(self.players()) == before:
                break

    def has_space(self):
        return len(self.humans) < ROOM_SIZE

    def join(self, ws, name, color, mode="normal"):
        if mode not in MODES:
            mode = "normal"
        human_colors = {p.color for p in self.humans.values()}
        want = color if (0 <= color < NUM_COLORS and color not in human_colors) else None
        if self.bots:                      # a bot gives up its seat
            victim = None
            if want is not None:
                for b in self.bots.values():
                    if b.color == want:
                        victim = b
                        break
            if victim is None:
                victim = random.choice(list(self.bots.values()))
            del self.bots[victim.id]
        if want is None:
            want = random.choice(self.free_colors())
        p = Player(self.next_id, name, want, ws=ws, spawn=self.spawn_point())
        p.mode = mode
        if mode == "noob":
            p.hp = 1
        self.next_id += 1
        self.humans[p.id] = p
        self.lb_dirty = True
        self.feed(p.name + " joined")
        return p

    def leave(self, p):
        if self.humans.pop(p.id, None) is None:
            return
        self.fill()                        # a bot takes the seat back
        self.lb_dirty = True
        self.feed(p.name + " left")

    # ---- messages ----
    def feed(self, text):
        self.send_all({"t": "f", "m": text})

    def send_all(self, obj):
        msg = json.dumps(obj, separators=(",", ":"))
        for p in list(self.humans.values()):
            asyncio.ensure_future(self.safe_send(p, msg))

    @staticmethod
    async def safe_send(p, msg):
        try:
            await p.ws.send_str(msg)
        except Exception:
            pass

    def leaderboard_msg(self):
        rows = [[p.id, p.name, p.color, p.kills, p.streak, 1 if p.alive else 0] for p in self.players()]
        return json.dumps({"t": "lb", "r": rows}, separators=(",", ":"))

    def state_msg(self, me):
        plist = []
        for q in self.players():
            if q is not me:
                if not q.alive:
                    continue
                if (q.x - me.x) ** 2 + (q.y - me.y) ** 2 > VIEW * VIEW:
                    continue
            flags = (1 if q.alive else 0) | (2 if q.invuln > 0 else 0)
            flat = []
            for s in q.segs:
                flat.append(int(s[0]))
                flat.append(int(s[1]))
            plist.append([q.id, int(q.x), int(q.y), round(q.ang, 2), q.hp, flags, flat])
        blist = []
        r2 = (VIEW + 100) ** 2
        for b in self.bullets:
            if (b[0] - me.x) ** 2 + (b[1] - me.y) ** 2 < r2:
                blist.append([int(b[0]), int(b[1]), int(b[2]), int(b[3]), b[6]])
        return json.dumps({"t": "s", "p": plist, "b": blist,
                           "r": round(max(0.0, me.respawn), 1), "kb": me.killed_by},
                          separators=(",", ":"))

    # ---- simulation ----
    def shoot(self, p):
        p.cd = FIRE_CD * (BOT_FIRE_SLOW if p.is_bot else 1.0)
        ca, sa = math.cos(p.ang), math.sin(p.ang)
        px, py = -sa, ca
        for i in (0, 1):                   # the two body parts behind the head carry the guns
            sx, sy = p.segs[i]
            for side in (-1, 1):           # one gun on each side = 4 guns
                mx = sx + px * side * (BODY_R + 4) + ca * 12
                my = sy + py * side * (BODY_R + 4) + sa * 12
                self.bullets.append([mx, my, ca * BULLET_SPEED, sa * BULLET_SPEED,
                                     BULLET_LIFE, p.id, p.color])

    def think(self, p, alive, dt):
        best, bd = None, 1e18
        for q in alive:
            if q is p:
                continue
            d = (q.x - p.x) ** 2 + (q.y - p.y) ** 2
            if d < bd:
                bd, best = d, q
        p.wob += dt * 1.7
        p.fire = False
        if best is not None:
            d = math.sqrt(bd)
            aim = math.atan2(best.y - p.y, best.x - p.x)
            desired = aim
            if d < 230:                     # circle the enemy instead of ramming it
                desired = aim + (1.3 if int(p.wob) % 2 == 0 else -1.3)
            p.fire = d < 420 and abs(angdiff(p.ang, aim)) < BOT_AIM_TOL
        else:
            desired = p.ang + math.sin(p.wob) * 0.5
        m = 200
        if p.x < m or p.x > W - m or p.y < m or p.y > H - m:
            desired = math.atan2(H / 2 - p.y, W / 2 - p.x)
        p.target = desired + math.sin(p.wob * 2) * 0.3
        p.power = 0.5 + 0.35 * p.skill

    def update_player(self, p, alive, dt):
        if not p.alive:
            p.respawn -= dt
            if p.respawn <= 0:
                p.do_spawn(self.spawn_point())
                p.killed_by = ""
            return
        if p.invuln > 0:
            p.invuln -= dt
        if p.is_bot:
            self.think(p, alive, dt)
        if p.power > 0.12:
            step = TURN * dt
            p.ang += max(-step, min(step, angdiff(p.ang, p.target)))
            sp = SPEED * min(1.0, p.power)
            p.x = max(0, min(W, p.x + math.cos(p.ang) * sp * dt))
            p.y = max(0, min(H, p.y + math.sin(p.ang) * sp * dt))
        prev = (p.x, p.y)
        for s in p.segs:                    # follow-the-leader body
            dx, dy = prev[0] - s[0], prev[1] - s[1]
            d = math.hypot(dx, dy)
            if d > GAP:
                s[0] = prev[0] - dx / d * GAP
                s[1] = prev[1] - dy / d * GAP
            prev = (s[0], s[1])
        p.cd = max(0.0, p.cd - dt)
        if p.fire and p.cd <= 0:
            self.shoot(p)

    @staticmethod
    def damage(shooter, victim):
        """how much one bullet hurts: god = infinite health / damage, noob = 1 health / 0 damage"""
        if victim.mode == "god":
            return 0
        if shooter is not None:
            if shooter.mode == "god":
                return max(victim.hp, 1)
            if shooter.mode == "noob":
                return 0
        return BULLET_DMG

    @staticmethod
    def hits(q, x, y):
        r = HEAD_R + 3
        if (q.x - x) ** 2 + (q.y - y) ** 2 < r * r:
            return True
        r2 = (BODY_R + 3) ** 2
        for sx, sy in q.segs:
            if (sx - x) ** 2 + (sy - y) ** 2 < r2:
                return True
        return False

    def kill(self, victim, killer_id):
        victim.alive = False
        victim.hp = 0
        victim.deaths += 1
        victim.respawn = RESPAWN
        victim.fire = False
        had_streak = victim.streak >= STREAK_AT
        victim.streak = 0
        killer = self.find(killer_id)
        self.lb_dirty = True
        if killer:
            gain = STREAK_BONUS if had_streak else 1
            killer.kills += gain
            killer.streak += 1
            victim.killed_by = killer.name
            text = "%s eliminated %s  +%d" % (killer.name, victim.name, gain)
            if had_streak:
                text += "  (KILLSTREAK BROKEN!)"
            elif killer.streak == STREAK_AT:
                text += "  - %s is on a KILLSTREAK!" % killer.name
            self.feed(text)

    def step(self, dt):
        players = self.players()
        alive = [p for p in players if p.alive]
        for p in players:
            self.update_player(p, alive, dt)
        keep = []
        sub = dt / 2
        for b in self.bullets:
            hit = False
            for _ in range(2):
                b[0] += b[2] * sub
                b[1] += b[3] * sub
                for q in alive:
                    if q.id == b[5] or not q.alive or q.invuln > 0:
                        continue
                    if self.hits(q, b[0], b[1]):
                        q.hp -= self.damage(self.find(b[5]), q)
                        if q.hp <= 0:
                            self.kill(q, b[5])
                        hit = True
                        break
                if hit:
                    break
            b[4] -= dt
            if not hit and b[4] > 0 and 0 <= b[0] <= W and 0 <= b[1] <= H:
                keep.append(b)
        self.bullets = keep

    async def run(self):
        last = time.perf_counter()
        lb_t = 0.0
        while self.humans:
            now = time.perf_counter()
            dt = min(0.1, now - last)
            last = now
            try:
                self.step(dt)
                lb_t += dt
                if self.lb_dirty or lb_t > 1.0:
                    self.lb_dirty = False
                    lb_t = 0.0
                    msg = self.leaderboard_msg()
                    for p in list(self.humans.values()):
                        asyncio.ensure_future(self.safe_send(p, msg))
                for p in list(self.humans.values()):
                    asyncio.ensure_future(self.safe_send(p, self.state_msg(p)))
            except Exception:
                traceback.print_exc()
            await asyncio.sleep(max(0.0, TICK - (time.perf_counter() - now)))
        self.task = None


ROOMS = []


def pick_room(mode="normal"):
    kind = "normal" if mode == "normal" else "special"
    for r in ROOMS:
        if r.mode == kind and r.has_space():
            return r
    r = Room(len(ROOMS) + 1, kind)
    ROOMS.append(r)
    return r


def clean_name(raw):
    name = "".join(ch for ch in str(raw) if ch.isprintable()).strip()[:12]
    return name or "Player"


async def ws_handler(request):
    ws = web.WebSocketResponse(heartbeat=20, max_msg_size=4096)
    await ws.prepare(request)
    room = None
    me = None
    try:
        async for msg in ws:
            if msg.type != WSMsgType.TEXT:
                continue
            try:
                data = json.loads(msg.data)
            except ValueError:
                continue
            kind = data.get("t")
            if kind == "join" and me is None:
                try:
                    color = int(data.get("c", 0))
                except (TypeError, ValueError):
                    color = 0
                mode = data.get("m", "normal")
                if mode not in MODES or (mode != "normal" and not pin_ok(data.get("pin"))):
                    mode = "normal"          # wrong or missing PIN -> normal mode only
                room = pick_room(mode)
                me = room.join(ws, clean_name(data.get("name")), color, mode)
                await ws.send_str(json.dumps(
                    {"t": "w", "id": me.id, "c": me.color, "room": room.num, "world": [W, H], "mode": me.mode},
                    separators=(",", ":")))
                if room.task is None:
                    room.task = asyncio.ensure_future(room.run())
            elif kind == "in" and me is not None:
                try:
                    a = float(data.get("a", 0))
                    pw = float(data.get("p", 0))
                except (TypeError, ValueError):
                    continue
                if math.isfinite(a) and math.isfinite(pw):
                    me.target = a
                    me.power = max(0.0, min(1.0, pw))
                    me.fire = bool(data.get("f", 0))
    finally:
        if room is not None and me is not None:
            room.leave(me)
    return ws


async def index(request):
    n = sum(len(r.humans) for r in ROOMS)
    return web.Response(text="Snake Arena server is running. Players online: %d\n" % n)


async def players_list(request):
    """names of the real players (no bots) - used by the Stats box in the game"""
    cors = {"Access-Control-Allow-Origin": "*"}
    if not pin_ok(request.query.get("pin")):
        return web.json_response({"error": "pin"}, status=403, headers=cors)
    rows = []
    for r in ROOMS:
        for p in r.humans.values():
            rows.append({"name": p.name, "c": p.color, "mode": p.mode})
    return web.json_response({"players": rows}, headers=cors)


def main():
    if web is None:
        raise SystemExit("aiohttp is not installed. Run: pip install aiohttp")
    app = web.Application()
    app.router.add_get("/", index)
    app.router.add_get("/ws", ws_handler)
    app.router.add_get("/players", players_list)
    port = int(os.environ.get("PORT", "8080"))
    web.run_app(app, host="0.0.0.0", port=port)


if __name__ == "__main__":
    main()
        
