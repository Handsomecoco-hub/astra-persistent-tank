import { AbstractPlayer } from '../players/abstract-player.ts'
import type { Decision, DecisionSegment, PlayerContext } from '../players/types.ts'
import type { BotContext } from './types.ts'
import type { Point, ReadonlyGameMap } from '../types.ts'
import { clamp } from '../math.ts'
import { sweepTank } from '../geometry.ts'
import { ammoRefillInterval } from '../rules.ts'

type Car = BotContext['self']
type Shell = BotContext['bullets'][number]
type Item = BotContext['powerups'][number]
const PI = Math.PI, TAU = 2 * PI, TURN = 3.9, SPEED = 108
const STEP = 6, DT = STEP / 120, H = 36, EPS = 1e-7
const abs = Math.abs, min = Math.min, max = Math.max, sqrt = Math.sqrt
const cos = Math.cos, sin = Math.sin, atan = Math.atan2
function diff(a: number, b: number) {
  const d = a - b
  return d - TAU * Math.round(d / TAU)
}
function len(x: number, y: number) { return sqrt(x * x + y * y) }
function dist(a: Point, b: Point) { return len(a.x - b.x, a.y - b.y) }
function dir(a: Point, b: Point) { return atan(b.y - a.y, b.x - a.x) }
function sq(x: number) { return x * x }
function dotDiff(a: number, b: number) { return 1 - cos(a - b) }

// Distance from a point to the actual four rounded tank parts in tank coordinates.
function gap(f: number, l: number) {
  l = abs(l)
  let d = sqrt(sq(max(0, -14 - f, f - 13)) + sq(max(0, l - 12, 9 - l))) - 2
  if (l < 9) d = min(d, sqrt(sq(max(0, abs(f) - 10)) + sq(max(0, l - 6))) - 3)
  if (f > 7) d = min(d, sqrt(sq(max(0, f - 23.7)) + sq(max(0, l - 1.7))) - 1.3)
  return d
}

// Traverse only the grid squares of the ray. The open ends of walls are round,
// including tips protruding into a square without a blocked edge.
class Arena {
  cols: number
  rows: number
  mask: Uint8Array
  ends: Uint8Array
  junction: Uint8Array
  touch = new Touch()
  links: number[][] = []
  centers: Point[] = []
  costs: (Int16Array | undefined)[] = []
  queue: Int16Array
  space: Float32Array
  hall: Uint8Array
  nx = 0
  ny = 0
  constructor(map: ReadonlyGameMap) {
    this.cols = map.cols
    this.rows = map.rows
    const n = map.cells.length
    this.mask = new Uint8Array(n)
    this.ends = new Uint8Array(n)
    this.queue = new Int16Array(n)
    this.space = new Float32Array(n)
    this.hall = new Uint8Array(n)
    const stride = map.cols + 1
    const tips = new Uint8Array(stride * (map.rows + 1))
    this.junction = new Uint8Array(tips.length)
    for (const w of map.walls) {
      const a = w.x1 / 64 + stride * (w.y1 / 64), b = w.x2 / 64 + stride * (w.y2 / 64)
      if (w.x1 === w.x2) {
        this.junction[min(a, b)] |= 4; this.junction[max(a, b)] |= 1
      } else {
        this.junction[min(a, b)] |= 2; this.junction[max(a, b)] |= 8
      }
      tips[w.x1 / 64 + stride * (w.y1 / 64)] = 1
      tips[w.x2 / 64 + stride * (w.y2 / 64)] = 1
    }
    for (const c of map.cells) {
      const i = c.id, j = c.y * stride + c.x
      const edges = [i - map.cols, i + 1, i + map.cols, i - 1]
      const next = []
      for (let k = 0; k < 4; k++) {
        if (c.walls[k]) this.mask[i] |= 1 << k
        else next.push(edges[k])
      }
      this.links.push(next)
      this.centers.push({ x: c.x * 64 + 32, y: c.y * 64 + 32 })
      this.ends[i] = tips[j] | tips[j + 1] * 2 | tips[j + stride] * 4 | tips[j + stride + 1] * 8
    }
    for (let id = 0; id < n; id++) {
      const degree = this.links[id].length, m = this.mask[id]
      const hall = m === 5 || m === 10
      this.hall[id] = hall ? m : degree === 1 ? 15 : 0
      let open = degree < 2 ? -49 : hall ? -19 : degree === 2 ? -8 : degree === 3 ? 12 : 25
      for (const a of this.links[id]) open += (this.links[a].length - 2.6) * 8 / degree
      this.space[id] = open
    }
  }
  // A doorway that leads only into a dead end offers no second
  // escape when a shot bounces across the entrance. Interpolate at
  // the doorway so an approach can be abandoned before crossing it.
  pocket(x: number, y: number, exempt: number) {
    const i = this.cell(x, y), walls = this.mask[i], c = this.centers[i]
    if (this.hall[i] === 15 && exempt !== i) {
      const exit = this.centers[this.links[i][0]]
      const toward = (x - c.x) * (exit.x - c.x) + (y - c.y) * (exit.y - c.y)
      return 1 - toward / 4096
    }
    const dx = x - c.x, dy = y - c.y
    const h = i + (dx > 0 ? 1 : -1), v = i + (dy > 0 ? this.cols : -this.cols)
    let n = 0
    if (!(walls & (dx > 0 ? 2 : 8)) && h !== exempt && this.hall[h] === 15) n += abs(dx)
    if (!(walls & (dy > 0 ? 4 : 1)) && v !== exempt && this.hall[v] === 15) n += abs(dy)
    return n / 64
  }
  room(x: number, y: number) {
    const id = this.cell(x, y), center = this.centers[id], walls = this.mask[id]
    const dx = x - center.x, dy = y - center.y
    const value = this.space[id]
    const towardX = walls & (dx > 0 ? 2 : 8) ? 0 : this.space[id + (dx > 0 ? 1 : -1)] - value
    const towardY = walls & (dy > 0 ? 4 : 1) ? 0 : this.space[id + (dy > 0 ? this.cols : -this.cols)] - value
    return value + (abs(dx) * towardX + abs(dy) * towardY) / 64
  }
  cell(x: number, y: number) {
    return clamp(x >> 6, 0, this.cols - 1) + this.cols * clamp(y >> 6, 0, this.rows - 1)
  }
  at(p: Point) { return this.cell(p.x, p.y) }
  field(id: number): Int16Array {
    const known = this.costs[id]
    if (known) return known
    const q = this.queue, d = new Int16Array(q.length).fill(999)
    d[id] = 0
    q[0] = id
    let n = 1
    for (let i = 0; i < n; i++) {
      const a = q[i], adj = this.links[a]
      for (let k = 0; k < adj.length; k++) {
        const b = adj[k]
        if (d[b] === 999) {
          q[n++] = b
          d[b] = d[a] + 1
        }
      }
    }
    this.costs[id] = d
    return d
  }
  // Unit direction. The last collision normal is read immediately by the caller.
  ray(x: number, y: number, u: number, v: number, limit: number, r = 5.7) {
    let ix = x >> 6, iy = y >> 6
    const sx = u < 0 ? -1 : 1, sy = v < 0 ? -1 : 1
    const rx = abs(u) > 1e-10 ? 1 / u : 1e15 * sx
    const ry = abs(v) > 1e-10 ? 1 / v : 1e15 * sy
    const bx = sx > 0 ? 2 : 8, by = sy > 0 ? 4 : 1
    let tx = ((ix + (sx > 0 ? 1 : 0)) * 64 - x) * rx
    let ty = ((iy + (sy > 0 ? 1 : 0)) * 64 - y) * ry
    const ax = abs(rx), ay = abs(ry)
    let best = limit, nx = 0, ny = 0
    for (let z = 0; z < 36; z++) {
      if (ix < 0 || iy < 0 || ix >= this.cols || iy >= this.rows) break
      const id = iy * this.cols + ix, m = this.mask[id]
      const x0 = ix * 64 - x, y0 = iy * 64 - y
      if (m & bx) {
        const d = tx - ax * r, t = d * v - y0
        if (d < best && t >= 0 && t <= 64) {
          best = max(0, d); nx = -sx; ny = 0
        }
      }
      if (m & by) {
        const d = ty - ay * r, t = d * u - x0
        if (d < best && t >= 0 && t <= 64) {
          best = max(0, d); nx = 0; ny = -sy
        }
      }
      let tips = this.ends[id]
      // A corner with both walls in this cell is already covered by their faces.
      if ((m & 9) === 9) tips &= ~1
      if ((m & 3) === 3) tips &= ~2
      if ((m & 12) === 12) tips &= ~4
      if ((m & 6) === 6) tips &= ~8
      for (let k = 0; tips; k++, tips >>= 1) {
        if (!(tips & 1)) continue
        const dx = x0 + (k & 1) * 64, dy = y0 + (k & 2) * 32
        const across = dx * v - dy * u
        if (abs(across) >= r) continue
        const along = dx * u + dy * v
        if (along <= 0 || along > best + r) continue
        const d = along - sqrt(r * r - across * across)
        if (d < best) {
          best = max(0, d)
          nx = (u * d - dx) / r
          ny = (v * d - dy) / r
        }
      }
      if (best <= min(tx, ty) + EPS) break
      if (tx < ty) { tx += 64 * ax; ix += sx }
      else { ty += 64 * ay; iy += sy }
    }
    this.nx = nx
    this.ny = ny
    return best
  }
  clear(x: number, y: number, a: number, b: number, radius = 5.7) {
    const dx = a - x, dy = b - y, d = len(dx, dy)
    return d < .01 || this.ray(x, y, dx / d, dy / d, d, radius) >= d
  }
  sees(a: Point, b: Point, r = 5.7) {
    return this.clear(a.x, a.y, b.x, b.y, r)
  }
}

interface Aim {
  angle: number
  value: number
  tank: number
  range: number
}
interface Dot extends Point { dx: number; dy: number; bit: number; pad: number }
interface BeamLine extends Point { u: number; v: number; d: number; r: number; ticks: number; lag: number }
interface Opp extends Point {
  car: Car
  d: number
  route: number
  bearing: number
  facing: number
  cd: number
  vx: number
  vy: number
  moving: number
  vis: boolean
  immune: number
  gunX: number
  gunY: number
  gunOpen: boolean
  heat: number
}
interface Guide extends Point { facing: number; invert: boolean; item: boolean; route: number }
interface ShotPlan {
  fire: boolean
  angle: number
  burst: boolean
  aim: Aim
}

class Forecast {
  points: Dot[][] = Array.from({ length: H + 1 }, () => [])
  lit: BeamLine[] = []
  bursts: Point[][] = Array.from({ length: H + 1 }, () => [])
  lines: BeamLine[][] = Array.from({ length: H + 1 }, () => [])
  size = 0
  near = 99
  heavy = 0
  count = 0
  maze!: Arena
  game!: BotContext
  me!: Car
  set(maze: Arena, game: BotContext, anchor: Car = game.self, skip?: Shell) {
    this.maze = maze
    this.me = anchor
    this.game = game
    this.near = 99
    this.heavy = this.size = this.count = 0
    this.lit.length = 0
    for (let j = 1; j <= H; j++) {
      this.points[j].length = 0
      this.lines[j].length = 0
      this.bursts[j].length = 0
    }
    const t = anchor
    for (const a of game.tanks) {
      if (!a.charging || !a.alive || a.id === t.id) continue
      // The engine fires in tank order, after the shooter's move.
      const ticks = max(0, Math.round(a.charging.left * 120) - (a.id < t.id ? 1 : 0))
      const k = clamp(Math.ceil(ticks / STEP), 1, H), p = a.charging.path
      for (let i = 1; i < p.length; i++) {
        const z = p[i - 1], d = dist(p[i], z) || .001
        const u = (p[i].x - z.x) / d, v = (p[i].y - z.y) / d
        if (abs((t.x - z.x) * v - (t.y - z.y) * u) > 100) continue
        const along = (t.x - z.x) * u + (t.y - z.y) * v
        if (along < -95 || along > d + 95) continue
        const line = { x: z.x, y: z.y, u, v, d, r: a.charging.radius ?? 2.7, ticks, lag: k - ticks / STEP }
        this.lines[k].push(line)
        this.lit.push(line)
        this.near = min(this.near, k * DT)
      }
    }
    for (const b of game.bullets) {
      if (b === skip) {
        this.near = min(this.near, max(.05, (dist(t, b) - 42) / 269))
        continue
      }
      if (b.held === t.id || dist(t, b) > 555) continue
      const speed = b.kind === 'shard' ? 190 : b.kind === 'homing' ? 161 : 140
      this.trace(b.x, b.y, b.vx / speed, b.vy / speed, speed, b.owner, b.bounces, b.life, b)
    }
    for (const m of game.mines) if (dist(t, m) < 108) this.near = min(this.near, .65)
  }
  fragments(x: number, y: number, start: number) {
    if (start >= H || len(x - this.me.x, y - this.me.y) > 380) return
    for (let i = 0; i < 12; i++) {
      const a = i * PI / 6
      this.trace(x, y, cos(a), sin(a), 190, -1, 1, .9, undefined, start)
    }
  }
  trace(x: number, y: number, u: number, v: number, speed: number, owner: number,
        bounces: number, life: number, bullet?: Shell, start = 0) {
    const me = this.me, map = this.maze
    const own = owner === me.id
    const mask = 1 << (this.count++ % 29)
    const grace = bullet?.grace ?? 0, age = bullet?.age ?? 0
    const frag = bullet?.fuse ?? 30
    const remote = !own && bullet?.kind === 'frag' && this.game.tanks[owner]?.alive
      ? this.game.tanks[owner].cooldown : 99
    const homing = speed === 161
    let range = -1, nx = 0, ny = 0, dx = u, dy = v
    let home: Point | undefined
    let turn = 0
    for (let k = start + 1; k <= H; k++) {
      const time = (k - start) * DT
      // The last physical tick still collides before the shell
      // disappears. Retain the interval containing that final sweep.
      if (time > life + DT) break
      if (frag <= time + DT * .5) {
        this.fragments(x, y, k - 1)
        break
      }
      if (homing && time + age >= .9) {
        if (!home || (k & 1)) {
          const team = this.game.tanks[owner]?.team
          let best = 1e5
          for (const t of this.game.tanks) {
            if (t.alive && t.team !== team && !t.camo) {
              const d = sq(x - t.x) + sq(y - t.y)
              if (d < best) { best = d; home = t }
            }
          }
          if (home) {
            const id = map.cell(x, y), dd = map.field(map.at(home))
            if (dd[id] > 1) {
              for (const next of map.links[id]) if (dd[next] < dd[id]) {
                home = map.centers[next]
                break
              }
            }
          }
        }
        if (home) {
          const a = atan(v, u)
          turn = clamp(diff(atan(home.y - y, home.x - x), a), -.175, .175)
          u = cos(a + turn * .58)
          v = sin(a + turn * .58)
          range = -1
        }
      }
      if (bullet?.held !== undefined && time < .4) {
        const p = this.game.tanks[bullet.held]
        const a = atan(v, u), side = bullet.spin ?? 1
        const to = atan(y - p.y, x - p.x) + side * PI / 2
        const h = a + clamp(diff(to, a), -.45, .45)
        u = cos(h); v = sin(h); range = -1
      }
      dx = x; dy = y
      let left = DT * speed
      for (let tries = 0; left > EPS && tries < 5; tries++) {
        if (range < 0) {
          range = map.ray(x, y, u, v, (H - k + 2) * DT * speed)
          nx = map.nx; ny = map.ny
        }
        const travel = min(left, range)
        x += u * travel
        y += v * travel
        range -= travel
        left -= travel
        if (range < EPS) {
          if (++bounces > 18) return
          x += nx * .02; y += ny * .02
          const proj = 2 * (u * nx + v * ny)
          u -= proj * nx; v -= proj * ny
          range = -1
        }
      }
      if (homing && home && turn) {
        const a = atan(v, u) + turn * .42
        u = cos(a); v = sin(a)
      }
      if (time > remote - .08 && time < .92 && sq(x - me.x) + sq(y - me.y) < sq(127 + k * 5.5)) {
        this.bursts[k].push({ x, y })
        this.near = min(this.near, time)
      }
      if (own && (!bounces || time < grace)) continue
      const d2 = sq(x - me.x) + sq(y - me.y)
      if (d2 > sq(51 + k * 5.6)) continue
      if (d2 < sq(43 + k * 4.5)) this.near = min(this.near, k * DT)
      this.size++
      if (k < 17) this.heavy++
      this.points[k].push({
        x, y, dx: x - dx, dy: y - dy, bit: mask,
        pad: homing && age + time >= .9 ? min(13, time * 10) :
          bullet?.held !== undefined ? min(15, time * 25) : bullet ? 0 : time * 1.6,
      })
    }
  }
}


// A search state describes a pose and the cost along the whole trajectory.
// The controller executes just the first few physics ticks before replanning.
class State {
  x = 0
  y = 0
  a = 0
  c = 1
  s = 0
  cost = 0
  score = 0
  hit = 0
  impact = 99
  gas = 0
  steer = 0
  parent?: State
  throttle = 0
  turn = 0
  margin = 999
  strike = 0
  blocked = 0
  hx = 0
  hy = 0
  hu = 0
  hv = 0
  wx = 0
  wy = 0
  hits = 0
  init(t: Car) {
    this.x = t.x; this.y = t.y; this.a = t.angle
    this.c = cos(this.a); this.s = sin(this.a)
    this.cost = this.hit = this.gas = this.steer = this.blocked = 0
    this.parent = undefined
    this.impact = 99; this.score = 0
    this.margin = 999
    this.strike = 0
    return this
  }
  copy(p: State) {
    this.x = p.x; this.y = p.y; this.a = p.a; this.c = p.c; this.s = p.s
    this.hit = p.hit; this.impact = p.impact; this.cost = p.cost
    this.parent = p.parent; this.score = p.score; this.throttle = p.throttle; this.turn = p.turn
    this.gas = p.gas; this.steer = p.steer; this.margin = p.margin
    this.blocked = p.blocked; this.strike = p.strike
    this.hx = p.hx; this.hy = p.hy; this.hu = p.hu; this.hv = p.hv
    this.wx = p.wx; this.wy = p.wy; this.hits = p.hits
    return this
  }
}

// A pursuer changes course as the search tank drives. Keep a separate
// projectile state in each branch. For the initial (unobserved) waypoint,
// use the poses observed when the steering target was last refreshed.
const HOME_ANGLE = 3.5 / 120, HOME_C = cos(HOME_ANGLE), HOME_S = sin(HOME_ANGLE)
const SEEK_BIT = 1 << 29
class Pursuit {
  shot?: Shell
  maze!: Arena
  game!: BotContext
  past: Point[] = Array.from({ length: 20 }, () => ({ x: 0, y: 0 }))
  previous = -100
  start = 0
  end = 0
  wx = 0
  wy = 0
  team = -1
  point: Dot = { x: 0, y: 0, dx: 0, dy: 0, bit: SEEK_BIT, pad: 0 }
  waypoint(x: number, y: number, tx: number, ty: number) {
    const map = this.maze, g = this.game
    let best = sq(x - tx) + sq(y - ty)
    for (const t of g.tanks) {
      if (!t.alive || t.id === g.self.id || t.team === this.team || t.camo) continue
      const d = sq(t.x - x) + sq(t.y - y)
      if (d < best) { best = d; tx = t.x; ty = t.y }
    }
    const id = map.cell(x, y), field = map.field(map.cell(tx, ty))
    if (field[id] > 1) {
      const next = map.links[id]
      for (let i = 0; i < next.length; i++) {
        if (field[next[i]] < field[id]) {
          const p = map.centers[next[i]]
          this.wx = p.x; this.wy = p.y
          return
        }
      }
    }
    this.wx = tx; this.wy = ty
  }
  locate(map: Arena, game: BotContext, tick: number) {
    const me = game.self, old = this.past[(this.previous + 1000) % 20]
    const span = tick - this.previous
    if (span > 0) for (let j = 0; j < min(20, span); j++) {
      const p = this.past[(tick + 20 - j) % 20]
      p.x = me.x + (span < 20 ? (old.x - me.x) * j / span : 0)
      p.y = me.y + (span < 20 ? (old.y - me.y) * j / span : 0)
    }
    this.previous = tick
    this.shot = undefined
    if (me.camo || (me.aegis ?? 0) > .8 || (me.magnet ?? 0) > .8) return
    let best = 269
    for (const b of game.bullets) {
      if (b.kind !== 'homing' || b.held !== undefined || b.life < .025 ||
          game.tanks[b.owner]?.team === me.team) continue
      const d = dist(b, me)
      if (d < best && d < b.life * 269 + 37) { best = d; this.shot = b }
    }
    const b = this.shot
    if (!b) return
    this.maze = map; this.game = game
    this.team = game.tanks[b.owner]?.team ?? -1
    this.start = Math.round(b.age * 120)
    this.end = Math.ceil(b.life * 120)
    const delta = max(0, (this.start - 109) % 13)
    const p = this.past[(tick + 20 - delta) % 20]
    this.waypoint(b.x - (delta + 1) * b.vx / 120, b.y - (delta + 1) * b.vy / 120, p.x, p.y)
    this.initialX = this.wx; this.initialY = this.wy
  }
  initialX = 0
  initialY = 0
  advance(q: State, k: number, ox: number, oy: number) {
    const b = this.shot!, map = this.maze
    const elapsed = (k - 1) * STEP
    if (elapsed >= this.end || (k > 1 && q.hits > 18)) return undefined
    let x = k === 1 ? b.x : q.hx, y = k === 1 ? b.y : q.hy
    let u = k === 1 ? b.vx / 161 : q.hu, v = k === 1 ? b.vy / 161 : q.hv
    let wx = k === 1 ? this.initialX : q.wx, wy = k === 1 ? this.initialY : q.wy
    let hits = k === 1 ? b.bounces : q.hits
    const oldX = x, oldY = y, age = this.start + elapsed
    for (let i = 1; i <= STEP && elapsed + i <= this.end; i++) {
      const t = age + i
      if (t >= 109) {
        if ((t - 109) % 13 === 0) {
          this.waypoint(x, y, ox + (q.x - ox) * i / STEP, oy + (q.y - oy) * i / STEP)
          wx = this.wx; wy = this.wy
        }
        const dx = wx - x, dy = wy - y, dot = u * dx + v * dy, cross = u * dy - v * dx
        if (dot > 0 && abs(cross) <= dot * .029175) {
          const n = 1 / len(dx, dy)
          u = dx * n; v = dy * n
        } else {
          const s = cross < 0 ? -HOME_S : HOME_S
          const uu = u * HOME_C - v * s
          v = v * HOME_C + u * s; u = uu
        }
      }
      let left = 161 / 120
      if (abs((x % 64) - 32) < 24.9 && abs((y % 64) - 32) < 24.9) {
        x += u * left; y += v * left
      } else for (let j = 0; j < 4 && left > EPS; j++) {
        const d = map.ray(x, y, u, v, left)
        x += u * d; y += v * d; left -= d
        if (left <= EPS) break
        const nx = map.nx, ny = map.ny
        x += nx * .02; y += ny * .02
        const dot = 2 * (nx * u + ny * v)
        u -= dot * nx; v -= dot * ny
        if (++hits > 18) { q.hits = hits; return undefined }
      }
    }
    q.hx = x; q.hy = y; q.hu = u; q.hv = v; q.wx = wx; q.wy = wy; q.hits = hits
    const p = this.point
    p.x = x; p.y = y; p.dx = x - oldX; p.dy = y - oldY
    p.pad = age + STEP < 109 ? 0 : min(2.3, .22 + .095 * k)
    return p
  }
}

// Backwards dynamic programming on a local grid, with one slice per
// 0.15 seconds. A cell can escape to any clear cell within 16 pixels of
// it. This relaxes the turning constraint; it only ranks partial plans.
// The forward simulations still have to drive and pass all contact tests.
const SIDE = 47, AREA = SIDE * SIDE, CENTER = 23, CLOSED = 10000
class EscapeField {
  open = new Uint8Array(0)
  rows = 0
  cols = 0
  dx = 0
  dy = 0
  depth = 0
  values = new Float32Array(11 * AREA)
  // Grid cell centers lie at 4, 12, ..., 60 px in each maze cell.
  build(m: Arena) {
    this.cols = m.cols * 8; this.rows = m.rows * 8
    this.open = new Uint8Array(this.cols * this.rows)
    for (let y = 0; y < this.rows; y++) {
      const a = y & 7, sy = a <= 1 ? 1 : a >= 6 ? 4 : 0
      for (let x = 0; x < this.cols; x++) {
        const id = (y >> 3) * m.cols + (x >> 3)
        const b = x & 7, sx = b <= 1 ? 8 : b >= 6 ? 2 : 0
        if (m.mask[id] & (sx | sy)) continue
        if (sx && sy && (a === 0 || a === 7 || b === 0 || b === 7)) {
          const corner = (a > 3 ? 4 : 1) * (b > 3 ? 2 : 1)
          if (m.ends[id] & corner) continue
        }
        this.open[y * this.cols + x] = 1
      }
    }
  }
  prepare(f: Forecast, depth: number) {
    if (!this.open.length) this.build(f.maze)
    this.dx = (f.me.x >> 3) - CENTER
    this.dy = (f.me.y >> 3) - CENTER
    this.depth = depth
    const data = this.values, valid = this.open
    const x0 = 8 * this.dx + 4, y0 = 8 * this.dy + 4
    for (let i = depth; i >= 1; i--) {
      const r = 2 * i + 2, base = i * AREA, start = CENTER - r, end = CENTER + r
      const dots = f.points[i * 3]
      for (let iy = start; iy <= end; iy++) {
        const y = this.dy + iy, from = y * this.cols + this.dx
        const row = base + iy * SIDE
        if (y < 0 || y >= this.rows) {
          data.fill(CLOSED, row + start, row + end + 1)
          continue
        }
        const py = y0 + iy * 8
        for (let ix = start; ix <= end; ix++) {
          const idx = row + ix
          if (this.dx + ix < 0 || this.dx + ix >= this.cols || !valid[from + ix]) {
            data[idx] = CLOSED
            continue
          }
          let value = 0
          if (i < depth) {
            const j = idx + AREA
            if (data[j]) {
              const a = min(data[j], data[j - 1], data[j + 1], data[j - SIDE], data[j + SIDE])
              if (a) {
                value = .92 * min(a,
                  data[j - 2], data[j + 2], data[j - SIDE * 2], data[j + SIDE * 2],
                  data[j - SIDE - 1], data[j - SIDE + 1], data[j + SIDE - 1], data[j + SIDE + 1])
              }
            }
          }
          const px = x0 + ix * 8
          for (let k = 0; k < dots.length; k++) {
            const b = dots[k], ux = b.x - px, uy = b.y - py
            const d2 = ux * ux + uy * uy
            if (d2 > 1681) continue
            // Approximate the closest approach between consecutive layers.
            const speed = b.dx * b.dx + b.dy * b.dy
            const dot = abs(ux * b.dx + uy * b.dy)
            const side = min(1, dot / (speed + .001))
            const d = sqrt(max(0, d2 - side * (2 * dot - side * speed))) - b.pad
            if (d < 30) value += .42 * sq(30 - d) + 2.7 * sq(max(0, 22 - d)) + (d < 16 ? 130 : 0)
          }
          data[idx] = min(870, value)
        }
      }
    }
  }
  estimate(q: State, depth: number) {
    if (!this.depth || depth > this.depth) return 0
    const x = q.x * .125 - .5 - this.dx, y = q.y * .125 - .5 - this.dy
    const ix = x | 0, iy = y | 0, r = depth * 2 + 2
    if (ix < CENTER - r || ix >= CENTER + r || iy < CENTER - r || iy >= CENTER + r) return 0
    const i = depth * AREA + iy * SIDE + ix, vx = x - ix, vy = y - iy
    const a = this.values[i], b = this.values[i + 1]
    const c = this.values[i + SIDE], d = this.values[i + SIDE + 1]
    const wa = a < CLOSED ? (1 - vx) * (1 - vy) : 0, wb = b < CLOSED ? vx * (1 - vy) : 0
    const wc = c < CLOSED ? (1 - vx) * vy : 0, wd = d < CLOSED ? vx * vy : 0
    const n = wa + wb + wc + wd
    return n > .001 ? (wa * a + wb * b + wc * c + wd * d) / n : 10
  }
}

// Hypothetical first shots from loaded guns are advisory. They do not
// count as hits and are discarded as soon as another observation arrives.
class PendingFire {
  dots: Dot[][] = Array.from({ length: 21 }, () => [])
  active = false
  clear() {
    if (this.active) for (let j = 1; j <= 20; j++) this.dots[j].length = 0
    this.active = false
  }
  add(m: Arena, me: Car, e: Opp) {
    const car = e.car
    if (e.d > 193 || e.d < 37 || e.cd > .27 || e.facing > 1.31 || car.charging ||
        car.camo || car.power === 'rail' || car.power === 'laser' || car.power === 'mine') return
    const start = max(0, e.cd, (e.facing - .14) / TURN)
    if (start > .28) return
    const x = e.x + e.vx * min(start, .16, e.moving)
    const y = e.y + e.vy * min(start, .16, e.moving)
    const lead = min(.13, start * .58 + .035)
    let tx = me.x + me.vx * lead, ty = me.y + me.vy * lead
    if (!m.clear(x, y, tx, ty, 5.7)) {
      if (e.d > 145) return
      tx = me.x + 22 * cos(me.angle); ty = me.y + 22 * sin(me.angle)
      if (!m.clear(x, y, tx, ty, 5.7)) return
    }
    const bearing = atan(ty - y, tx - x)
    const da = diff(bearing, car.angle)
    const wait = max(start, (abs(da) - .076) / TURN)
    if (wait > .29) return
    const a = car.angle + clamp(da, -TURN * (wait + .012), TURN * (wait + .012))
    const u = cos(a), v = sin(a), speed = car.power === 'homing' ? 161 : 140
    const distance = m.ray(x, y, u, v, 210)
    if (distance < 29) return
    const threat = max(.25, 1 - 2.25 * wait) * clamp((221 - e.d) / 98, .32, 1)
    const scatter = car.power === 'scatter' && car.ammo > 1
    this.active = true
    for (let j = scatter ? -1 : 0; j <= (scatter && car.ammo > 2 ? 1 : 0); j++) {
      const c = j ? cos(a + .17 * j) : u, s = j ? sin(a + .17 * j) : v
      const reach = j ? m.ray(x + 27.75 * u, y + 27.75 * v, c, s, 170) : distance - 27.75
      for (let k = 1; k <= 20; k++) {
        const f = (k * DT - wait) * speed
        if (f < 0) continue
        if (f > reach) break
        const px = x + 27.75 * u + f * c, py = y + 27.75 * v + f * s
        if (sq(px - me.x) + sq(py - me.y) > sq(43 + k * 5.5)) continue
        this.dots[k].push({ x: px, y: py, dx: c, dy: s, bit: 0, pad: threat * (j ? .63 : 1) })
      }
    }
  }
  cost(q: State, k: number) {
    const list = this.dots[k]
    let value = 0
    for (let i = 0; i < list.length; i++) {
      const p = list[i], x = p.x - q.x, y = p.y - q.y
      const d2 = x * x + y * y
      if (d2 > 43 * 43) continue
      const r = sqrt(d2)
      const g = max(-4, gap(x * q.c + y * q.s, y * q.c - x * q.s) - 3.4)
      value += p.pad * (.009 * sq(43 - r) + .29 * sq(max(0, 8 - g)))
    }
    return value
  }
}

// A tank fits within 28.1 pixels of a single junction's four wall segments.
// Project the rounded parts onto each face. At a tip use its nearest core point.
// Track contact needs the point on the wall as well as the separating normal.
class Touch {
  mask = 0
  depth = 0
  nx = 0
  ny = 0
  px = 0
  py = 0
  mark(part: number, depth: number, nx: number, ny: number, x: number, y: number) {
    if (depth <= 1e-8) return
    this.mask |= part
    if (depth > this.depth) {
      this.depth = depth
      this.nx = nx; this.ny = ny
      this.px = x + nx * 3; this.py = y + ny * 3
    }
  }
  tip(part: number, f: number, l: number, c: number, s: number, r: number, dx: number, dy: number) {
    const d2 = f * f + l * l
    if (d2 >= r * r) return
    if (d2 < 1e-12) {
      const n = 1 / (len(dx, dy) || 1)
      this.mark(part, r, -dx * n, -dy * n, dx, dy)
      return
    }
    const d = sqrt(d2)
    this.mark(part, r - d, (l * s - f * c) / d, -(l * c + f * s) / d, dx, dy)
  }
  test(m: Arena, x: number, y: number, c: number, s: number) {
    this.mask = 0; this.depth = 0
    const ix = (x + 32) >> 6, iy = (y + 32) >> 6
    const j = m.junction[iy * (m.cols + 1) + ix]
    if (!j) return 0
    const dx = ix * 64 - x, dy = iy * 64 - y
    const ac = abs(c), as = abs(s), ax = abs(dx), ay = abs(dy)
    if ((j & 5) && ax < 28.1) {
      const n = dx > 0 ? 1 : -1, f = n * c, l = -n * s
      const u = f > 0 ? 13 : -14, w = l > 0 ? 12 : -12
      const h = u * f + 5 - ax
      if (h + 12 * as > 1e-8) {
        const sy = u * s + w * c
        if (j & (sy < dy ? 1 : 4)) this.mark(w > 0 ? 2 : 1, h + 12 * as, -n, 0, dx, sy)
        if (h > 9 * as) {
          const other = u * s - w * c * .75
          if (j & (other < dy ? 1 : 4)) this.mark(w < 0 ? 2 : 1, h - 9 * as, -n, 0, dx, other)
        }
      }
      const b = 23.7 * f + 1.7 * as + 4.3 - ax
      if (b > 1e-8 && (b < 4.3 || (j & (dy > 0 ? 1 : 4)))) {
        const sy = 23.7 * s + (l > 0 ? 1.7 : -1.7) * c
        if (j & (sy < dy ? 1 : 4)) this.mark(4, b, -n, 0, dx, sy)
      }
    }
    if ((j & 10) && ay < 28.1) {
      const n = dy > 0 ? 1 : -1, f = n * s, l = n * c
      const u = f > 0 ? 13 : -14, w = l > 0 ? 12 : -12
      const h = u * f + 5 - ay
      if (h + 12 * ac > 1e-8) {
        const sx = u * c - w * s
        if (j & (sx < dx ? 8 : 2)) this.mark(w > 0 ? 2 : 1, h + 12 * ac, 0, -n, sx, dy)
        if (h > 9 * ac) {
          const other = u * c + w * s * .75
          if (j & (other < dx ? 8 : 2)) this.mark(w < 0 ? 2 : 1, h - 9 * ac, 0, -n, other, dy)
        }
      }
      const b = 23.7 * f + 1.7 * ac + 4.3 - ay
      if (b > 1e-8 && (b < 4.3 || (j & (dx > 0 ? 8 : 2)))) {
        const sx = 23.7 * c - (l > 0 ? 1.7 : -1.7) * s
        if (j & (sx < dx ? 8 : 2)) this.mark(4, b, 0, -n, sx, dy)
      }
    }
    const d2 = ax * ax + ay * ay
    if (d2 < 790) {
      const f = dx * c + dy * s, l = dy * c - dx * s
      if (f > 0) this.tip(4, f - clamp(f, 1.3, 23.7), l - clamp(l, -1.7, 1.7), c, s, 4.3, dx, dy)
      if (d2 < 553) {
        const a = f - clamp(f, -14, 13)
        if (l < 0) this.tip(1, a, l - clamp(l, -12, -9), c, s, 5, dx, dy)
        else this.tip(2, a, l - clamp(l, 9, 12), c, s, 5, dx, dy)
        if (d2 < 322) this.tip(4, f - clamp(f, -10, 10), l - clamp(l, -6, 6), c, s, 6, dx, dy)
      }
    }
    return this.mask
  }
}

// Free motion has a closed form. For contacts, resolve steering and drive
// separately. A stalled track changes the actual heading around its pivot.
function drive(q: State, maze: Arena, da: number, travel: number, fine = false) {
  if (da === 0 && travel === 0) return 0
  const a = q.a + da, c = da ? cos(a) : q.c, s = da ? sin(a) : q.s
  const f = travel * (1 + .081 * da * da)
  const x = q.x + f * (q.c * (5 / 12) + c * (7 / 12))
  const y = q.y + f * (q.s * (5 / 12) + s * (7 / 12))
  const h = maze.touch
  if (!h.test(maze, x, y, c, s)) {
    q.x = x; q.y = y; q.c = c; q.s = s; q.a = a
    return 0
  }
  const n = fine ? 6 : 3, turn = da / n, ct = cos(turn), st = sin(turn)
  const steps = fine && abs(travel) > 4.8 ? 2 : 1, step = travel / (steps * n)
  const pc = cos(step / 21), ps = sin(step / 21)
  let xx = q.x, yy = q.y, u = q.c, v = q.s, angle = q.a
  for (let i = 0; i < n; i++) {
    if (turn) {
      const cx = u * ct - v * st, cy = u * st + v * ct
      let tx = xx, ty = yy
      for (let pass = 0; pass < 3; pass++) {
        if (!h.test(maze, tx, ty, cx, cy)) {
          xx = tx; yy = ty; u = cx; v = cy; angle += turn
          break
        }
        tx += h.nx * (h.depth + .001)
        ty += h.ny * (h.depth + .001)
        if (sq(tx - xx) + sq(ty - yy) > sq(52 * abs(turn) + .01)) break
      }
    }
    if (travel === 0) continue
    for (let j = 0; j < steps; j++) {
      const dx = step * u, dy = step * v
      const mask = h.test(maze, xx + dx, yy + dy, u, v)
      if (!mask) { xx += dx; yy += dy; continue }
      if (mask === 1 || mask === 2) {
        const sign = mask === 1 ? -1 : 1, sn = ps * sign
        const rx = dx + h.px, ry = dy + h.py
        const tx = xx + rx * (1 - pc) + ry * sn, ty = yy + ry * (1 - pc) - rx * sn
        const cx = u * pc - v * sn, cy = u * sn + v * pc
        let px = tx, py = ty
        if (h.test(maze, px, py, cx, cy)) {
          px += h.nx * (h.depth + .001); py += h.ny * (h.depth + .001)
        }
        if (sq(tx - px) + sq(ty - py) <= sq(abs(step) * .5 + .001) && !h.test(maze, px, py, cx, cy)) {
          xx = px; yy = py; u = cx; v = cy; angle += sign * step / 21
          continue
        }
      }
      if (!h.test(maze, xx + dx, yy, u, v)) xx += dx
      if (!h.test(maze, xx, yy + dy, u, v)) yy += dy
    }
  }
  q.x = xx; q.y = yy; q.c = u; q.s = v; q.a = angle
  return sq(xx - x) + sq(yy - y) + 104 * sq(angle - a)
}

function ready(t: Car, now: number) {
  if (t.charging) return t.charging.left + .46
  if (t.power === 'mine') return (t.powerShots - 1) * .46 + t.cooldown + .46
  if (t.ammo || t.powerShots || now >= 70) return t.cooldown
  return max(t.cooldown, min(70 - now, (1 - t.ammoProgress) * ammoRefillInterval(now)))
}

function movingEnemy(t: Car, me: Car, map: Arena, d: number, route: number, now: number): Opp {
  const bearing = dir(me, t)
  const speed = len(t.vx, t.vy)
  let moving = 0
  if (speed > 7 && !t.charging) {
    moving = map.ray(t.x, t.y, t.vx / speed, t.vy / speed, min(speed * 1.6, 155), 20) / speed
  }
  const gunX = t.x + 22 * cos(t.angle), gunY = t.y + 22 * sin(t.angle)
  const gunOpen = d < 190 && map.clear(me.x, me.y, gunX, gunY, 5.6)
  const facing = abs(diff(t.angle, bearing + PI))
  return {
    x: t.x, y: t.y, car: t, d, route, bearing, facing, gunX, gunY, gunOpen,
    heat: max(ready(t, now), (facing - .14) / TURN),
    cd: ready(t, now), vx: t.vx, vy: t.vy, moving,
    vis: map.sees(me, t),
    immune: max(t.aegis ?? 0, t.magnet ?? 0),
  }
}

const loot = {
  shield: 14, rail: 13, homing: 13, camo: 12, magnet: 12, aegis: 12,
  rapid: 6, scatter: 5, frag: 7, laser: 6, mine: -9,
}

export class ContestantBot extends AbstractPlayer {
  private maze!: Arena
  private game!: BotContext
  private me!: Car
  private forecast = new Forecast()
  private seeker = new Pursuit()
  private field = new EscapeField()
  private pending = new PendingFire()
  private enemies: Opp[] = []
  private friends: Car[] = []
  private goal?: Opp
  private isolated = false
  private waitingSince = -1
  private allyNear?: Car
  private guide!: Guide
  private lootId = -1
  private lastEnemy = -1
  private lastGoal = -1
  private lastGas = 0
  private lastSteer = 0
  private lastAngle = 0
  private time = 0

  private routeCells: number[] = []
  private nextBend?: Point
  private extraLength = 0
  private plan!: ShotPlan
  private swarm: State[] = []
  private protected = 0
  private aura = 0
  private stealth = 0
  private saved: State[] = []
  private warm = new State()
  private escape = new State()
  private scratch: State[] = []
  private emergencyPaths: State[] = []
  private memoryPeriod = 18
  private rememberedGas: number[] = []
  private rememberedSteer: number[] = []
  private committed = 0
  private routeTick = -100
  private tick = 0
  private oldAim = 0
  private lastShotAt = -10
  private wantFight = false
  private readyIn = 0
  private seekCover = false
  private controlSpace = false
  private driveIn = false
  private heading = 0
  private goalDist = 0
  private closing = false
  private focus = false
  private settling = false

  private assess() {
    const me = this.me, maze = this.maze, game = this.game
    this.enemies.length = this.friends.length = 0
    this.goal = undefined
    const id = maze.at(me), field = maze.field(id)
    let best = 1e6
    for (const t of game.tanks) {
      if (!t.alive || t.id === me.id) continue
      if (t.team === me.team) { this.friends.push(t); continue }
      const d = dist(me, t)
      const route = field[maze.at(t)] * 64
      const e = movingEnemy(t, me, maze, d, route, this.time)
      this.enemies.push(e)
      const value = max(d, route * .82) - (e.vis ? 104 : 0) -
        (t.id === this.lastEnemy ? 66 : 0) + (t.shield ? 96 : 0) + (t.camo ? 250 : 0) +
        min(300, e.immune * 105) + (t.kit && t.kit.type !== 'camo' ? 148 : 0) -
        min(65, e.cd * 80 + e.facing * 14)
      if (value < best) { best = value; this.goal = e }
    }
    const e = this.goal
    this.lastEnemy = e?.car.id ?? -1
    this.settling = !e
    this.isolated = false
    this.allyNear = undefined
    if (e && this.enemies.length === 1 && this.friends.length) {
      const to = maze.field(maze.at(e))
      let support = 1e5
      for (const friend of this.friends) {
        if (!this.allyNear || dist(friend, me) < dist(this.allyNear, me)) this.allyNear = friend
        support = min(support, max(dist(e, friend), to[maze.at(friend)] * 52))
      }
      // Make the opponent face two firing directions instead of offering
      // two successive one-on-one fights in the same narrow passage.
      if (support > 227 && e.d < 240 && e.route < 360 && this.time < 109) {
        if (this.waitingSince < 0) this.waitingSince = this.time
        this.isolated = this.time - this.waitingSince < min(3.4, (support - 160) / 95)
      } else this.waitingSince = -1
    } else this.waitingSince = -1

  }

  // Arrival times on the cell graph. A long-lived mine across a doorway
  // can make a detour quicker. A mine about to expire may be worth waiting
  // for. The contact checks in the motion search still have the final say.
  private mineStamp = -100
  private mineFrom = -1
  private mineTo = -1
  private mineCount = -1
  private detour = new Int16Array(200)
  private mineCost = new Float64Array(200)
  private minePrev = new Int16Array(200)
  private mineDone = new Uint8Array(200)
  private mineFree(a: Point, b: Point) {
    const dx = b.x - a.x, dy = b.y - a.y
    const scale = 1 / max(.01, dx * dx + dy * dy)
    for (const mine of this.game.mines) {
      const x = mine.x - a.x, y = mine.y - a.y
      const t = clamp((dx * x + dy * y) * scale, 0, 1)
      if (t < .001 || sq(x - dx * t) + sq(y - dy * t) > 24 * 24) continue
      const eta = t / (sqrt(scale) * SPEED)
      if (eta < mine.life + .12 && eta + .21 > mine.armIn && eta + .27 > this.protected) return false
    }
    return true
  }
  private avoidMines(start: number, goal: number) {
    const map = this.maze, mines = this.game.mines
    if (!mines.length || goal === start) return undefined
    const via = this.detour
    if (this.mineFrom === start && this.mineTo === goal && this.mineStamp + 32 > this.tick &&
        this.mineCount === mines.length) return via
    this.mineFrom = start; this.mineTo = goal; this.mineCount = mines.length; this.mineStamp = this.tick
    const cost = this.mineCost, prev = this.minePrev, done = this.mineDone
    done.fill(0); cost.fill(1e6); via.fill(-1); prev.fill(-1)
    cost[start] = 0
    const n = map.centers.length
    for (let it = 0; it < n; it++) {
      let id = -1, best = 1e6
      for (let i = 0; i < n; i++) {
        if (!done[i] && cost[i] < best) { best = cost[i]; id = i }
      }
      if (id < 0 || id === goal) break
      done[id] = 1
      const origin = map.centers[id]
      for (const v of map.links[id]) {
        if (done[v]) continue
        const to = map.centers[v], dx = to.x - origin.x, dy = to.y - origin.y
        const d2 = max(1, dx * dx + dy * dy), step = sqrt(d2) / 97
        let eta = best + step
        if (eta >= cost[v]) continue
        for (const m of mines) {
          if (m.life < best || m.armIn > eta + .24 || this.protected > eta + .22) continue
          const x = m.x - origin.x, y = m.y - origin.y
          const along = clamp((dx * x + dy * y) / d2, 0, 1)
          const gap = sq(x - along * dx) + sq(y - along * dy)
          if (gap > 25 * 25) continue
          const t = best + step * along
          const wait = max(0, m.life - t + .2)
          const bypass = gap < 12 * 12 ? 42 : gap < 18 * 18 ? 3 : .64
          eta = max(eta, best + step + min(wait, bypass))
        }
        if (id === start && v === this.lastGoal) eta -= .035
        if (eta < cost[v]) { cost[v] = eta; prev[v] = id }
      }
    }
    for (let v = goal; prev[v] >= 0; v = prev[v]) via[prev[v]] = v
    return via
  }

  private navigate(): Guide {
    const me = this.me, map = this.maze, foe = this.goal, start = map.at(me)
    const field = map.field(start)
    let target: Point = foe ?? me
    let choice: Item | undefined, best = 0
    const attack = this.aura > .85 || this.stealth > .8
    for (const p of this.game.powerups) {
      const idx = map.at(p), d = max(dist(me, p), field[idx] * 61)
      const eta = d / 93
      if (eta > p.life + .15 || p.type === 'mine' || (p.type === 'shield' && me.shield)) continue
      const dd = map.field(idx)
      let theirs = 30, ally = 30
      for (const a of this.enemies) theirs = min(theirs, max(dist(a, p), dd[map.at(a)] * 61) / 93)
      for (const a of this.friends) ally = min(ally, max(dist(a, p), dd[map.at(a)] * 61) / 93)
      const duel = foe && foe.d < 220 && (foe.vis || foe.gunOpen)
      if (duel && foe.d < 142 && eta > 1.5 && foe.immune < .2 && !foe.car.shield) continue
      if (p.type === 'scatter' && me.ammo < 6 && this.time < 59 && d > 92) continue
      const value = loot[p.type] - eta + (idx === this.lootId ? 1.35 : 0) -
        min(11, max(0, (eta - theirs - .5) * 3.2)) - (ally < eta - .75 ? 8 : 0) -
        (duel ? 2.6 : 0) - (attack && foe && foe.route < 370 ? 10 : 0) -
        (me.powerShots > 0 && me.power !== 'mine' && loot[p.type] < 10 ? 4 : 0)
      if (value > best) { best = value; choice = p; target = p }
    }
    this.lootId = choice ? map.at(choice) : -1
    this.wantFight = !choice && !!foe
    const goal = map.at(target), costs = map.field(goal)
    const route = costs[start] * 64
    this.nextBend = undefined
    this.routeCells.length = 0
    if (start === goal || (dist(me, target) < 530 && map.sees(me, target, 23) && this.mineFree(me, target))) {
      return { x: target.x, y: target.y, facing: dir(me, target), invert: false, item: !!choice, route }
    }
    const via = this.avoidMines(start, goal)
    let cur = start, heading = me.angle
    for (let k = 0; k < 8 && cur !== goal; k++) {
      let next = cur, best = -1e6
      const origin = k === 0 ? me : map.centers[cur]
      for (const v of map.links[cur]) {
        if (via && via[cur] >= 0) { next = via[cur]; break }
        const center = map.centers[v]
        const a = dir(origin, center)
        if (costs[v] >= costs[cur] + (k ? 0 : 1)) continue
        let s = -costs[v] * 65 - abs(diff(a, heading)) * 6 - dist(origin, center) * .5 -
          dist(center, target) * .08 + (k === 0 && this.lastGoal === v ? 21 : 0)
        if (map.sees(origin, center, 22)) s += 11
        if (!choice && this.allyNear && k < 4) {
          const f = this.allyNear, d = dist(f, center)
          if (d < 141) s -= (141 - d) * .47
        }
        if (this.aura < .3) for (const mine of this.game.mines)
          if (dist(center, mine) < 37 && mine.life > k * .45) s -= 168
        if (s > best) { best = s; next = v }
      }
      if (next === cur) break
      this.routeCells.push(next)
      heading = dir(map.centers[cur], map.centers[next])
      cur = next
    }
    this.lastGoal = this.routeCells[0] ?? -1
    let waypoint: Point = map.centers[start], look = -1
    for (let i = this.routeCells.length - 1; i >= 0; i--) {
      const v = this.routeCells[i], pos = v === goal ? target : map.centers[v]
      if (map.sees(me, pos, i === 0 ? 18.8 : 22.3) && (!via || this.mineFree(me, pos))) {
        waypoint = pos; look = i; break
      }
    }
    // Never oscillate between our cell's center and an open doorway
    // merely because the barrel clearance exceeds the clearance of a track.
    if (look < 0 && this.lastGoal >= 0) {
      waypoint = map.centers[this.lastGoal]
      look = 0
    }
    if (!via && look >= 0 && look + 1 < this.routeCells.length && dist(me, waypoint) < 134) {
      const id = this.routeCells[look + 1]
      this.nextBend = id === goal ? target : map.centers[id]
      this.extraLength = dist(waypoint, this.nextBend)
    }
    const a = dir(me, waypoint)
    const same = this.guide && this.guide.x === waypoint.x && this.guide.y === waypoint.y
    const limit = same ? (this.guide.invert ? 1.02 : 2.13) : this.lastGas < 0 ? 1.38 : 1.94
    const invert = abs(diff(a, me.angle)) > limit && (route > 265 || !!choice)
    return { x: waypoint.x, y: waypoint.y, facing: a, invert, item: !!choice, route }
  }


  // Evaluate a shot against moving, stopping and stationary targets. Steering
  // at the muzzle is independent of the random error applied to the velocity.
  private shotTarget = -1
  private shotRange = 999
  private traceShot(angle: number, offset: number, careful: boolean) {
    const me = this.me, map = this.maze
    const rail = me.power === 'rail', laser = me.power === 'laser'
    const speed = me.power === 'homing' ? 161 : 140
    const c = cos(angle), s = sin(angle)
    const safe = this.aura
    this.shotTarget = -1; this.shotRange = 999
    if (!rail && map.ray(me.x, me.y, c, s, 28.25) < 28.25) return -3
    let x = me.x + c * 27.75, y = me.y + s * 27.75
    let u = offset ? cos(angle + offset) : c, v = offset ? sin(angle + offset) : s
    let traveled = 0, best = 0, risk = 0
    const cap = rail ? 1500 : laser ? 1400 : me.power === 'frag' ? 420 : 820
    const bmax = rail ? 0 : laser ? 6 : careful ? 7 : 5
    for (let b = 0; b <= bmax && traveled < cap; b++) {
      const d = rail ? cap : map.ray(x, y, u, v, cap - traveled)
      const nx = map.nx, ny = map.ny
      if (b && (laser || traveled < 389)) {
        const vx = me.x - x, vy = me.y - y
        const at = clamp(vx * u + vy * v, 0, d)
        const gap2 = sq(vx - at * u) + sq(vy - at * v)
        const range = traveled + at
        if (laser && gap2 < 29 * 29 && this.protected < .38) {
          if (gap2 < 24 * 24 || sweepTank(x, y, d * u, d * v, me) !== null) return -3
        } else if (!laser && gap2 < 38 * 38 && safe * speed < range + 5) {
          if (range < 76 && gap2 < 30 * 30 && this.shotRange + 5 > range) return -2
          if (range >= 231 && range < 398 && gap2 < 30 * 30 && this.shotRange > range - 26) {
            risk = max(risk, (this.maze.hall[this.maze.at(me)] ? .49 : .22) * (b < 3 ? 1 : .5))
          }
          if (range < 231) {
            const a = max(0, 1 - range / 248) * (gap2 < 25 * 25 ? 1.65 : .68)
            risk = max(risk, a * (this.shotRange + 10 < range ? .43 : 1))
          }
        }
      }
      for (const f of this.friends) {
        const vx = f.x - x, vy = f.y - y
        const at = clamp(vx * u + vy * v, 0, d), range = traveled + at
        if (!rail && !laser && range > 505) continue
        const t = min(.34, rail ? .45 : laser ? .35 : range / speed)
        const ax = vx + f.vx * t, ay = vy + f.vy * t
        const q = clamp(ax * u + ay * v, 0, d)
        const r = min(sq(vx - at * u) + sq(vy - at * v), sq(ax - q * u) + sq(ay - q * v))
        if (r < (rail ? 1444 : 961) && (f.aegis ?? 0) < t + .1) {
          if (rail || laser || range < 106) return -2
          if (this.shotRange + 16 > range) risk = max(risk, 1.3 - range * .0024)
        }
      }
      for (const e of this.enemies) {
        const vx = e.x - x, vy = e.y - y
        let along = vx * u + vy * v
        if (along < -160 || along > d + 160) continue
        const cross = vx * v - vy * u
        if (abs(cross) > 170) continue
        const mv = e.vx * u + e.vy * v, sideways = e.vx * v - e.vy * u
        const t = rail ? .45 : laser ? .35 : max(0, (traveled + along - 16) / speed)
        if ((e.car.aegis ?? 0) > t + .08 || (!rail && !laser && e.immune > t - .17 && e.immune > 0)) continue
        const z = rail ? 27 : 18.8
        let q = 0, range = traveled + clamp(along, 0, d)
        const ft = rail || laser ? t :
          min(max(.01, (traveled + along - 16) / max(36, speed - mv)), 1.55)
        const full = min(ft, e.moving), damp = min(e.moving, t * .42, .39)
        const stop = sq(cross) + sq(max(0, -along, along - d))
        const fwd = sq(cross + sideways * full) + sq(max(0, -(along + mv * full), along + mv * full - d))
        const mid = sq(cross + sideways * damp) + sq(max(0, -(along + mv * damp), along + mv * damp - d))
        if (min(stop, fwd, mid) > z * z * 1.55 && (range >= 107 || stop > 800)) continue
        const rs = max(0, 1 - stop / (z * z))
        const rf = max(0, 1 - fwd / (z * z))
        const rm = max(0, 1 - mid / sq(z + 3))
        const likely = max(.24, min(.8, 1 - ft * .56)) * (abs(e.car.steer) > .6 ? .76 : 1)
        q = .36 * max(rs, rf, rm) + .64 * (.67 * (likely * rf + (1 - likely) * rs) + .33 * rm)
        if (rf > rs && rf > rm) range += full * mv
        else if (rm > rs) range += damp * mv
        range = max(traveled, range)
        if (range < 104 && b === 0 && !rail && !laser && abs(cross) < 28) {
          const gx = e.gunX - x, gy = e.gunY - y
          const z = clamp(u * gx + v * gy, 0, d)
          const gap = sq(gx - u * z) + sq(gy - v * z)
          if (gap < 30) q = max(q, (z < 26 ? .96 : z < 54 ? .6 : .28) - .009 * gap)
          if (careful && range < 54 && q < .76 && stop < 780) {
            const at = sweepTank(x, y, u * min(58, d), v * min(58, d), e.car)
            if (at !== null && at * min(58, d) < 20) q = max(q, .86)
          }
        }
        const value = q * (rail || laser ? .99 - .038 * b :
          (1.18 / (1 + range / 242)) * (1 - .055 * b)) *
          (e.car.camo ? max(.18, 1 - (5 - e.car.camo.left) * 1.7) : 1)
        if (value > best) {
          best = value
          this.shotTarget = e.car.id
          this.shotRange = range
        }
      }
      if (traveled + d >= cap || (best > .53 && !careful && !laser) || rail) break
      traveled += d
      x += u * d + nx * (laser ? .03 : .02)
      y += v * d + ny * (laser ? .03 : .02)
      const h = 2 * (u * nx + v * ny)
      u -= h * nx; v -= h * ny
    }
    return best - risk
  }

  // A beam locks us in place. Near misses matter less than whether
  // a moving round will actually reach a part of the stationary hull.
  private canCharge(a: number, steps: number) {
    const f = this.forecast, me = this.me, c = cos(a), s = sin(a)
    const duration = steps * DT
    if (this.seeker.shot && this.aura < duration + .11 && f.near < duration + .24) return false
    for (const e of this.enemies) {
      if (this.aura > duration + .11 || e.car.charging || e.d > 199) continue
      const soon = e.heat + max(0, e.d - 55) / 164
      if ((e.vis || e.gunOpen) && soon < duration + .15 && !me.shield && !this.stealth) return false
    }
    for (let k = 1; k <= steps + 3; k++) {
      const t = k * DT
      if (t > this.aura - .025) {
        const rounds = f.points[k]
        for (let j = 0; j < rounds.length; j++) {
          const p = rounds[j], x = p.x - me.x, y = p.y - me.y
          if (sq(x) + sq(y) > sq(36 + p.pad)) continue
          const mx = x - p.dx * .55, my = y - p.dy * .55
          const space = min(gap(x * c + y * s, y * c - x * s), gap(mx * c + my * s, my * c - mx * s))
          if (space < p.pad + 6.2) return false
        }
        for (const p of f.bursts[k]) if (dist(p, me) < 94) return false
      }
      if (t > this.protected - .02) {
        for (const b of f.lines[k]) {
          if (sweepTank(b.x, b.y, b.d * b.u, b.d * b.v, me, b.r + 3) !== null) return false
        }
      }
    }
    return true
  }

  // Cross-track interval of a rail shot that covers the opponent after the
  // wind-up. Include braking, turning into either exit and reversing. A
  // narrow hallway can constrain the whole set to less than a beam width.
  private probe = new State()
  private railPlan(plan: ShotPlan, readyNow: boolean) {
    const me = this.me, p = this.probe, left = me.powerTime
    let best = -1e6, reserve = -90, wanted = 0, range = 0
    let attacked = false
    for (const e of this.enemies) {
      const car = e.car
      if ((car.aegis ?? 0) > .44 || (car.camo && car.camo.left < 4.71)) continue
      let low = -1e6, high = 1e6
      let sum = 0
      for (let k = 0; k < 13; k++) {
        p.init(car)
        const gas = k === 0 ? 0 : (k & 1) ? 1 : -1
        for (let j = max(0, Math.round((car.charging?.left ?? 0) / DT)); j < 9; j++) {
          if (k === 0) break
          let turn = k <= 2 ? 0 : k <= 4 ? -1 : k <= 6 ? 1 : 0
          if (k > 6) {
            const angle = e.bearing + ((k <= 8) ? PI / 2 : (k <= 10) ? -PI / 2 : 0) + (gas < 0 ? PI : 0)
            turn = clamp(diff(angle, p.a) / (TURN * DT), -1, 1)
          }
          drive(p, this.maze, turn * TURN * DT, gas * SPEED * DT, false)
        }
        const dx = p.x - me.x, dy = p.y - me.y
        const d = max(37, len(dx, dy)), offset = diff(atan(dy, dx), e.bearing)
        const normal = (p.s * dx - p.c * dy) / d, across = abs((p.c * dx + p.s * dy) / d)
        const plus = max(23.7 * normal + 1.7 * across + 12, 13.4 * abs(normal) + 12 * across + 12.5)
        const minus = max(-23.7 * normal + 1.7 * across + 12, 13.4 * abs(normal) + 12 * across + 12.5)
        low = max(low, offset - Math.asin(min(.96, minus / d)))
        high = min(high, offset + Math.asin(min(.96, plus / d)))
        sum += offset
      }
      const certainty = (high - low) * .5 * e.d - .012 * max(0, e.d - 27)
      const bias = certainty > 1 ? (low + high) * .5 : (low + high) * .39 + sum * (.22 / 13)
      const a = e.bearing + clamp(bias, -20 / e.d, 20 / e.d)
      const danger = e.vis && e.d < 121 && e.heat < .29 && !me.shield && this.protected < .5
      const value = certainty - abs(diff(a, me.angle)) * 1.9 - (car.shield ? 5 : 0)
        - (car.kit?.type === 'aegis' ? 45 : 0) - (danger ? 16 : 0)
      if (value > best) {
        best = value; reserve = certainty; range = e.d; wanted = a; attacked = danger
        plan.aim = { angle: a, value: 1, tank: car.id, range: e.d }
      }
    }
    if (best < -1e5 || !readyNow || me.charging) return plan
    const off = diff(wanted, me.angle)
    if (abs(off) > .033 + max(0, reserve - 2) / max(range, 100)) return plan
    if (attacked && this.aura < .52 && left > .34) return plan
    const need = left > 9 ? .5 : left > 6.5 ? -1.9 : left > 2.5 ? -5.5 : -32
    if (reserve < need && !(this.time > 117 || (best > -10 && range < 111))) return plan
    const angle = me.angle + clamp(off, -TURN / 120, TURN / 120)
    if (!this.canCharge(angle, 9)) return plan
    if (this.friends.length) {
      for (const dev of [-.012, 0, .012])
        if (this.traceShot(angle, dev, true) < -1) return plan
    }
    plan.fire = true
    plan.angle = angle
    return plan
  }

  private incoming = new Forecast()
  private coneLow = new Float64Array(15)
  private coneHigh = new Float64Array(15)
  private coneWeight = new Float64Array(15)
  private crossCoverage = 0
  private bestCoverage = 0
  private strikeAngle = 0
  private strikeValue = 0

  // For each possible escape, find the angular interval in which a projectile
  // reaches the moving silhouette. Downweight routes that run into other shells.
  private interception(e: Opp) {
    const me = this.me, f = this.incoming, p = this.probe
    const speed = me.power === 'homing' ? 161 : 140
    f.set(this.maze, this.game, e.car)
    const low = this.coneLow, high = this.coneHigh, wt = this.coneWeight
    const maxTime = clamp(Math.ceil((e.d - 13) / (DT * speed)) + 5, 9, 21)
    let total = 0
    for (let i = 0; i < 15; i++) {
      p.init(e.car)
      const gas = i === 0 ? 0 : i % 2 ? 1 : -1
      let weight = i === 0 ? 1.65 : i < 3 ? 1.26 : i < 7 ? 1.18 : .93
      if (e.car.throttle * gas > .7) weight *= 1.46
      if (e.car.stuck > .14 && !gas) weight *= 1.5
      let lo = 1e4, hi = -1e4
      const held = e.car.charging?.left ?? 0
      for (let k = 1; k <= maxTime; k++) {
        if (gas && k * DT > held) {
          let turn = i <= 2 ? 0 : i <= 4 ? -1 : i <= 6 ? 1 : i <= 8 ? -.46 : .46
          if (i >= 11) {
            const goal = e.bearing + (i <= 12 ? -PI / 2 : PI / 2) + (gas < 0 ? PI : 0)
            turn = clamp(diff(goal, p.a) / (DT * TURN), -1, 1)
          }
          if (k === 1 && i > 6) turn = e.car.steer
          drive(p, this.maze, turn * DT * TURN, gas * DT * SPEED, false)
        }
        const dx = p.x - me.x, dy = p.y - me.y, d = len(dx, dy), range = 27.75 + DT * speed * k
        const dif = d - range
        if (dif < -29) break
        if (abs(dif) < 17) {
          const a = diff(atan(dy, dx), e.bearing)
          const span = sqrt(max(0, 287 - dif * dif) / max(1, d * range))
          lo = min(lo, a - span); hi = max(hi, a + span)
        }
        if (dif > -3 && dif < 29) {
          const bx = dx + 21 * p.c, by = dy + 21 * p.s, bd = len(bx, by)
          if (abs(bd - range) < 5.45) {
            const a = diff(atan(by, bx), e.bearing)
            const span = sqrt(max(0, 29.7 - sq(bd - range)) / max(1, bd * range))
            lo = min(lo, a - span); hi = max(hi, a + span)
          }
        }
        if (k <= 14 && !e.car.shield && weight > .17) {
          const list = f.points[k]
          for (let j = 0; j < list.length; j++) {
            const b = list[j], x = b.x - p.x, y = b.y - p.y
            if (x * x + y * y < 29 * 29 &&
                gap(x * p.c + y * p.s, y * p.c - x * p.s) < 3.3) {
              weight *= .09
              break
            }
          }
        }
      }
      low[i] = lo; high[i] = hi; wt[i] = weight; total += weight
    }
    let best = -1, bestAim = e.bearing, fire = -1, shoot = me.angle
    const acc = diff(me.angle, e.bearing)
    for (let j = -9; j <= 11; j++) {
      const a = j > 9 ? acc + (j === 10 ? -.0325 : .0325) : j * .049
      if (abs(a) > .75) continue
      const angle = a + e.bearing, x = cos(angle), y = sin(angle)
      if (this.maze.ray(me.x, me.y, x, y, max(29, e.d - 16)) < max(29, e.d - 16)) continue
      let gain = 0
      for (let i = 0; i < 15; i++) {
        const room = min(high[i] - a, a - low[i])
        if (room > -.024) gain += wt[i] * clamp(.54 + room * 19, 0, 1)
      }
      const cover = gain / max(.01, total)
      const score = cover - .13 * abs(a) - .085 * abs(a - acc)
      if (score > best) { best = score; bestAim = angle }
      if (abs(a - acc) < .03251 && cover > fire) { fire = cover; shoot = angle }
    }
    this.crossCoverage = max(0, fire)
    this.bestCoverage = max(0, best)
    this.strikeAngle = bestAim
    this.strikeValue = shoot
  }

  // Score the 0.9 seconds before homing starts. After that, a clear
  // direction to the next cell is preferable to circling behind a wall.
  private launch(angle: number, foe: Opp) {
    const map = this.maze, me = this.me
    let u = cos(angle), v = sin(angle)
    if (map.ray(me.x, me.y, u, v, 29.5) < 29.5) return -1e4
    let x = me.x + 27.75 * u, y = me.y + 27.75 * v
    let left = 144.9, count = 0, value = 0
    while (left > .001 && count < 5) {
      const d = map.ray(x, y, u, v, left)
      const nx = map.nx, ny = map.ny
      if (count && this.aura < .98) {
        const dx = me.x - x, dy = me.y - y, at = clamp(u * dx + v * dy, 0, d)
        if (sq(dx - u * at) + sq(dy - v * at) < 38 * 38) return -1e4
      }
      for (const a of this.friends) {
        const dx = a.x - x, dy = a.y - y, at = clamp(u * dx + v * dy, 0, d)
        if (sq(dx - u * at) + sq(dy - v * at) < 40 * 40) return -1e4
      }
      const tx = foe.x - x, ty = foe.y - y, z = clamp(u * tx + v * ty, 0, d)
      if (sq(tx - u * z) + sq(ty - v * z) < 18 * 18 && foe.immune < .1)
        value = max(value, 155 + (left - z) * .48)
      left -= d; x += d * u; y += d * v
      if (left < .001) break
      const dot = 2 * (u * nx + v * ny)
      x += nx * .02; y += ny * .02; u -= dot * nx; v -= dot * ny; count++
    }
    const id = map.cell(x, y), cost = map.field(map.at(foe))
    let tx = foe.x, ty = foe.y
    if (cost[id] > 1) {
      for (const n of map.links[id]) if (cost[n] < cost[id]) {
        tx = map.centers[n].x; ty = map.centers[n].y; break
      }
    }
    const dot = ((tx - x) * u + (ty - y) * v) / max(1, len(tx - x, ty - y))
    const gain = (foe.route - cost[id] * 64) * .68 + (foe.d - len(foe.x - x, foe.y - y)) * .32
    return value + gain + 50 * dot - 22 * count - 28 * abs(diff(angle, me.angle))
  }
  private launchAngle = 0
  private launchNow = false
  private planHoming(foe: Opp, aim: Aim) {
    const me = this.me
    const shot = me.angle + clamp(diff(aim.angle, me.angle), -.0325, .0325)
    let best = this.launch(shot, foe), a = shot
    const press = me.powerTime < 1.5 || foe.d < 179
    const move = min(this.launch(shot - .011, foe), this.launch(shot + .011, foe), best)
    for (let k = -16; k <= 16; k++) {
      const angle = me.angle + k * .186
      const score = this.launch(angle, foe)
      if (score > best) { a = angle; best = score }
    }
    this.launchNow = move > -500 && (press || move >= best - 52 || me.powerTime < 6)
    this.launchAngle = shot
    aim.angle = this.launchNow ? shot : a
    aim.tank = foe.car.id
    aim.value = best > -500 ? .8 : 0
  }

  private firing(): ShotPlan {
    const me = this.me, g = this.game, foe = this.goal, nav = this.guide
    const aim: Aim = { angle: nav.facing + (nav.invert ? PI : 0), tank: -1, range: 999, value: 0 }
    const plan: ShotPlan = { fire: false, angle: me.angle, burst: false, aim }
    this.crossCoverage = this.bestCoverage = 0
    const readyNow = me.cooldown <= 1 / 120 && !me.charging
    if (!foe || me.charging) return plan
    const owned = g.bullets.find(b => b.owner === me.id && b.kind === 'frag' && b.primed)
    if (owned) {
      if (readyNow) {
        let nd = 1e5
        for (const e of this.enemies) if (this.maze.sees(owned, e, 4.5)) nd = min(nd, dist(e, owned))
        const safe = dist(me, owned) > 120 || this.aura > .72
        if ((safe && (nd < 62 || (nd < 90 && (owned.fuse ?? 1) < .25))) ||
            (dist(me, owned) > 206 && foe.d < 152 && nd > 175)) {
          plan.fire = plan.burst = true
          this.forecast.fragments(owned.x, owned.y, 0)
        }
      }
      return plan
    }
    if (me.power === 'mine') {
      plan.fire = readyNow && this.friends.every(t => dist(me, t) > 66) && this.forecast.near > .24
      return plan
    }
    if (this.readyIn > .78) return plan
    if (me.power === 'rail') return this.railPlan(plan, readyNow)
    const beam = me.power === 'laser'
    const homing = me.power === 'homing'
    const scatter = me.power === 'scatter'
    const offset = scatter && me.ammo === 1 ? -.17 : 0
    const urgent = this.time > 112
    const close = this.enemies.some(e => e.vis && e.d < 230)
    let value = .09
    const consider = (angle: number) => {
      const r = this.traceShot(angle, offset, false)
      if (r <= 0) return
      const turn = abs(diff(angle, me.angle))
      const bonus = abs(diff(angle, this.lastAngle)) < .092 ? .043 : 0
      const score = r + bonus - max(0, turn - .13) * (beam ? .053 : .104)
      if (score > value) {
        value = score; aim.angle = angle; aim.value = r
        aim.tank = this.shotTarget; aim.range = this.shotRange
      }
    }
    if (foe.d < 755 || beam || homing) {
      for (const e of this.enemies) {
        if (e.gunOpen) consider(atan(e.gunY - me.y, e.gunX - me.x) - offset)
        if (e.vis) {
          consider(e.bearing - offset)
          const lead = min(e.moving, beam ? .35 : max(0, (e.d - 43) / 140))
          if (lead > .02) {
            consider(atan(e.y + e.vy * lead - me.y, e.x + e.vx * lead - me.x) - offset)
            consider(atan(e.y + e.vy * lead * .5 - me.y, e.x + e.vx * lead * .5 - me.x) - offset)
          }
        }
      }
      consider(me.angle); consider(this.lastAngle)
      if (me.cooldown < .32 && (!close || value < .45 || beam)) {
        const step = beam ? .047 : .061
        const radius = beam ? PI : 1.95
        for (let a = -radius; a < radius; a += step) consider(me.angle + a)
      }
      if (aim.tank >= 0) {
        const a = aim.angle
        for (let j = -3; j <= 3; j++) if (j) consider(a + .015 * j)
      }
    }
    this.launchNow = false
    if (homing && (aim.value < .35 || foe.d > 180 || me.powerTime < 2)) this.planHoming(foe, aim)
    const duel = foe.vis && !foe.car.camo && foe.d < 185 && !scatter && !beam &&
      foe.immune <= 0 && abs(diff(foe.bearing, me.angle)) < .89 &&
      me.cooldown < .17 && (foe.d < 126 || this.forecast.size < 360)
    if (duel) {
      this.interception(foe)
      if (this.bestCoverage > .34 && (aim.tank === foe.car.id || aim.value < .55)) {
        const r = this.traceShot(this.strikeAngle, 0, false)
        if (r > .06 && (r > aim.value * .44 || this.bestCoverage > .68)) {
          aim.angle = this.strikeAngle
          aim.range = this.shotRange
          aim.tank = foe.car.id
          aim.value = max(r, this.bestCoverage)
        }
      }
    }
    // In a straight passage the tank cannot put its entire hull to
    // either side of the centreline. Aim there instead of following
    // a track against a wall. Ignore oblique and point-blank shots.
    let lane = 0
    if (!me.power && me.ammo >= 2 && foe.vis && !foe.car.camo && foe.immune <= 0 &&
        foe.d >= 92 && foe.d < 212 && me.cooldown < .28 && (aim.tank === foe.car.id || aim.value < .43)) {
      const id = this.maze.at(foe), hall = this.maze.hall[id]
      if (hall === 5 || hall === 10) {
        const center = this.maze.centers[id]
        const dx = (hall === 5 ? foe.x : center.x) - me.x
        const dy = (hall === 5 ? center.y : foe.y) - me.y
        const side = hall === 5 ? abs(dy) : abs(dx)
        const theta = atan(dy, dx)
        if (side < foe.d * .21 && abs(diff(theta, me.angle)) < .64 &&
            this.maze.clear(me.x, me.y, me.x + dx, me.y + dy, 6.5)) {
          const r = this.traceShot(theta, 0, false)
          if (r > .075 && this.shotTarget === foe.car.id && this.shotRange < foe.d + 6) {
            lane = r
            aim.angle = theta
            aim.range = this.shotRange
            aim.tank = foe.car.id
            aim.value = max(.66, r)
          }
        }
      }
    }
    if (aim.tank >= 0) this.lastAngle = aim.angle
    if (!readyNow || (!me.powerShots && me.ammo < 1)) return plan
    if (this.stealth > .15 && !beam &&
        (foe.d > (this.stealth > .72 ? 59 : 73) || !foe.vis && !foe.gunOpen)) return plan
    if (beam && !this.canCharge(me.angle, 7)) return plan
    const available = me.ammo
    const threshold = beam ? .32 : this.time >= 69 || urgent ? .12 :
      available > 7 ? .19 : available > 5 ? .28 : available > 3 ? .37 : available > 1 ? .48 : .60
    let a = me.angle + clamp(diff(aim.angle, me.angle), -TURN / 120, TURN / 120)
    if (duel && !lane && this.crossCoverage > .57 && this.crossCoverage > this.bestCoverage * .93)
      a = this.strikeValue
    if (homing && this.launchNow && !duel) a = this.launchAngle
    let quality = this.traceShot(a, offset, true)
    const range = this.shotRange
    if (lane && this.shotTarget === foe.car.id) {
      const err = abs(diff(aim.angle, a))
      if (err < .011 && quality > .065 && quality > lane - .09)
        quality = max(.69, quality)
      if (err > .018 && err < .24 && this.forecast.near > .16 && foe.d > 107) return plan
    }
    if (duel && !lane && quality > .05 && range < 179 && this.shotTarget === foe.car.id) {
      const coverage = this.crossCoverage
      if (coverage > .62) quality = max(quality, coverage)
      if (coverage + .095 < this.bestCoverage && abs(diff(aim.angle, me.angle)) > .035 &&
          foe.d > 73 && this.forecast.near > .12) return plan
      if (quality > 0 && range > 73 && !homing && me.ammo <= 6 && this.time < 60 &&
          coverage < .26 && foe.heat > .11) return plan
    }
    if (quality < -1) return plan
    if (!beam && !homing) {
      const victim = this.game.tanks[this.shotTarget]
      if (victim && abs(diff(a, dir(me, victim))) > 1.83 && range > 151 && this.aura < 1) return plan
      if (range > 213 && this.time < 42 && available < 7 && !me.power) return plan
      if (!me.power && this.aura < .25 && !me.shield && !foe.vis && foe.d < 162 &&
          this.shotTarget === foe.car.id && !foe.gunOpen && range > 90 && foe.heat < .23 &&
          abs(diff(a, foe.bearing)) > .26 && quality < .82) return plan
    }
    if (scatter && me.ammo >= 2) {
      for (const b of [-.17, .17]) {
        if (b > 0 && me.ammo < 3) continue
        const side = this.traceShot(a, b, true)
        if (side <= -1) return plan
        quality = max(quality, side)
      }
    }
    if (homing && this.launchNow && abs(diff(a, this.launchAngle)) < .01) quality = max(.88, quality)
    else if (homing && abs(diff(aim.angle, a)) < .13 && quality >= -.04) quality = max(.78, quality)
    if (this.stealth > .28 && !beam && (quality < .64 || range > 57)) return plan
    if (quality < threshold && !(range < 73 && quality > .275)) return plan
    if (this.time < 62 && !me.power && range > 92 && available < 8 &&
        this.time - this.lastShotAt < (available > 4 ? .95 : 1.55) && abs(diff(a, this.oldAim)) < .13) return plan
    if (!me.power && available < 5 && this.time < 52 && range > 120 &&
        this.time - this.lastShotAt < (available < 3 ? 1.7 : .92)) return plan
    // Keep a pair of rounds for the point-blank exchange. When alone in
    // a duel the chance of a stray ricochet hitting a second target is nil.
    if (!me.power && this.time < 59 && this.aura < .32 && !me.shield) {
      const lone = this.enemies.length === 1
      const reserve = (lone ? 3 : 2) - (this.time > 44 ? 1 : 0)
      // When a duel lasts longer than the initial magazine, distinguish a
      // round due back in time for the next trigger from the last round.
      if (lone && !this.friends.length && this.time < 50 && available <= 5 &&
          foe.vis && !foe.car.shield && !foe.car.camo && range > 51 && foe.d > 81) {
        const refill = (1 - me.ammoProgress) * ammoRefillInterval(this.time)
        const stock = available + (refill < .52 ? 1 : 0)
        const cover = this.crossCoverage
        const chase = foe.heat > .32 && foe.d < 108 && abs(diff(a, foe.bearing)) < .19
        if (!chase && quality < .94 && cover < .73 && stock <= 1) return plan
        if (foe.d > 96 && stock <= 2 && quality < .88 && cover < .58 && !chase) return plan
        if (foe.d > 117 && stock <= 4 && cover < .46 && quality < .79 &&
            this.time - this.lastShotAt < min(1.32, .4 + refill * .65)) return plan
      }
      if (available <= reserve && range > 69 && foe.d > 102 && this.crossCoverage < .72) return plan
      if (lone && range > 145 && available < 6 && this.time < 43 && this.crossCoverage < .5) return plan
      if (lone && range > 193 && available < 9 && this.time < 34 && quality < .68) return plan
      if (range > 68 && available < 5 && this.crossCoverage < .39 &&
          this.time - this.lastShotAt < 1.04 && foe.d > 107 && !this.closing) return plan
    }
    if (!beam && !homing && !scatter && me.power !== 'rapid' && foe.vis &&
        foe.d > 84 && foe.d < 152 && foe.heat > .24 && this.forecast.near > .18 &&
        this.aura < .45 && range < 164 && abs(diff(a, foe.bearing)) < .33) {
      const radial = cos(foe.bearing) * foe.vx + sin(foe.bearing) * foe.vy
      if (radial < 40 && min(foe.heat - .11, .34) * (108 - radial) > foe.d - 107 &&
          quality < .95 && me.throttle > -.5 && !foe.car.shield) return plan
    }
    if (quality < aim.value * (range < 55 ? .57 : beam ? .92 : .80) &&
        abs(diff(aim.angle, a)) < .45) return plan
    if (beam || range > 150 || quality < .28) {
      const q1 = this.traceShot(a, offset + .0115, true)
      const q2 = this.traceShot(a, offset - .0115, true)
      if (min(q1, q2) < -1 || (beam && min(q1, q2) < .08) ||
          (q1 + quality * 2 + q2 < threshold * 3 && !homing)) return plan
    }
    plan.fire = true; plan.angle = a
    if (!beam) {
      const xx = me.x + cos(a) * 27.75, yy = me.y + sin(a) * 27.75
      if (scatter && me.ammo > 1) {
        this.forecast.trace(xx, yy, cos(a - .17), sin(a - .17), 140, me.id, 0, 7.5)
        if (me.ammo > 2) this.forecast.trace(xx, yy, cos(a + .17), sin(a + .17), 140, me.id, 0, 7.5)
      }
      this.forecast.trace(xx, yy, cos(a + offset), sin(a + offset), homing ? 161 : 140, me.id, 0, 7.5)
    }
    return plan
  }


  private hurt(q: State, bit: number, time: number) {
    if (q.hit & bit) return
    if (this.me.shield && !q.hit) {
      const rushing = this.goal && this.goal.d < 157 && !this.goal.car.shield &&
        this.goal.immune < .2 && this.readyIn < .34
      q.cost += rushing ? 75 : 334 - 76 * time
    }
    else q.cost += 45000 - 8300 * time
    q.hit |= bit
    q.impact = min(q.impact, time)
  }
  private danger(q: State, k: number, oldX: number, oldY: number, da: number, urgent = false) {
    const t = k * DT, f = this.forecast
    const x = q.x, y = q.y, c = q.c, s = q.s
    const seeker = this.seeker.shot && this.seeker.advance(q, k, oldX, oldY)
    if (t > this.aura - .025) {
      const list = f.points[k]
      for (let i = seeker ? -1 : 0; i < list.length; i++) {
        const p = i < 0 ? seeker! : list[i], rx = p.x - x, ry = p.y - y
        if (q.hit & p.bit) continue
        const d2 = rx * rx + ry * ry
        if (d2 > sq(68 + p.pad)) continue
        const raw = sqrt(d2) - p.pad
        if (raw < 68) {
          const load = max(.2, 1 - t * .48)
          q.cost += load * (.00131 * sq(68 - raw) + .006 * sq(max(0, 41 - raw)))
        }
        if (raw > 40) continue
        let margin = gap(rx * c + ry * s, ry * c - rx * s) - 2.7
        if (margin < 12) {
          const wx = rx - (p.dx - x + oldX) * .5, wy = ry - (p.dy - y + oldY) * .5
          const scale = 1 - .125 * da * da
          const mc = c * scale + da * .5 * s, ms = s * scale - da * .5 * c
          margin = min(margin, gap(wx * mc + wy * ms, wy * mc - wx * ms) - 2.7)
          if (margin < 4.2 && k < 14) {
            // A physical tick moves the tank first. The shell then sweeps
            // from its previous position against that already-updated pose.
            const bx = p.dx / STEP, by = p.dy / STEP
            margin = min(margin,
              gap((rx - bx) * c + (ry - by) * s, (ry - by) * c - (rx - bx) * s) - 2.7,
              gap((wx - bx) * mc + (wy - by) * ms, (wy - by) * mc - (wx - bx) * ms) - 2.7)
          }
        }
        margin -= p.pad
        q.margin = min(q.margin, margin)
        if (margin < (urgent ? .12 : k < 5 ? .36 : .72)) this.hurt(q, p.bit, t)
        else if (margin < 13) {
          const r = max(.18, 1 - t * .46)
          q.cost += r * (.09 * sq(13 - margin) + 3.9 * sq(max(0, 5.1 - margin)))
        }
      }
    }
    // The other tank can burst the shell before its automatic fuse.
    // Keep some distance without assuming a specific detonation tick.
    if (f.bursts[k].length && t > this.aura - .14 && !urgent) {
      for (const b of f.bursts[k]) {
        const d = dist(q, b)
        if (d > 118) continue
        const exposed = this.maze.sees(q, b, 4.3)
        const risk = .0034 * sq(118 - d) + .025 * sq(max(0, 71 - d))
        q.cost += risk * (1 - .51 * t) * (exposed ? 1 : .46) * (this.me.shield ? .4 : 1)
      }
    }
    if (!urgent && this.pending.active && k <= 20 && this.aura < t) {
      const risk = this.pending.cost(q, k)
      q.cost += risk * (this.me.shield && !q.hit ? .19 : .87)
    }
    if (this.protected > t + .025) return
    const rays = f.lines[k]
    for (let i = 0; i < rays.length; i++) {
      const b = rays[i]
      const px = x + b.lag * (oldX - x), py = y + b.lag * (oldY - y)
      const dx = px - b.x, dy = py - b.y, along = dx * b.u + dy * b.v
      const z = clamp(along, 0, b.d)
      if (sq(dx - z * b.u) + sq(dy - z * b.v) > sq(32 + b.r)) continue
      const a = q.a - da * b.lag, u = cos(a), v = sin(a)
      // Signed support of the two tracks and the muzzle toward this line.
      const side = dy * b.u - dx * b.v, lateral = abs(b.u * u + b.v * v)
      const alongGun = (side > 0 ? 1 : -1) * (b.v * u - b.u * v)
      const extent = max((alongGun > 0 ? 13 : -14) * alongGun + 12 * lateral + 2,
        23.7 * alongGun + 1.7 * lateral + 1.3)
      let margin = abs(side) - b.r - extent
      if (margin < 1 && (along < 26 || along > b.d - 26) &&
          sweepTank(b.x, b.y, b.u * b.d, b.v * b.d, { x: px, y: py, angle: a }, b.r + .1) === null)
        margin = 1
      q.margin = min(q.margin, margin)
      if (margin < (urgent ? .04 : .27)) this.hurt(q, 1 << 30, b.ticks / 120)
      else q.cost += 1.3 * sq(max(0, 4.4 - margin))
    }
    for (const m of this.game.mines) {
      if (t < m.armIn - .02 || t > m.life) continue
      const d2 = sq(x - m.x) + sq(y - m.y)
      if (d2 < 23.4 * 23.4) this.hurt(q, 1 << 31, t)
      else if (d2 < 34 * 34) q.cost += .022 * sq(34 - sqrt(d2))
    }
  }

  // Evaluate how much of the space on either side of the opponent's
  // firing line remains accessible. Reversing into the corner of a wide
  // cell can be as dangerous as entering a one-cell hallway.
  private escapeRoom(q: State, dx: number, dy: number, d: number, t: number, delay: number) {
    const m = this.maze, x = q.x, y = q.y
    const u = dx / d, v = dy / d
    const left = m.ray(x, y, v, -u, 38, 17.7), right = m.ray(x, y, -v, u, 38, 17.7)
    const back = m.ray(x, y, -u, -v, 48, 18)
    let side = max(left, right), weak = min(left, right)
    const flight = clamp(delay + (d - 43) / 140, .17, .9)
    if (side < 27 || back < 16) {
      // A diagonal exit may work even if a purely lateral step doesn't.
      if (back > 14) {
        const l = m.ray(x, y, .8 * v - .6 * u, -.8 * u - .6 * v, 41, 17.7)
        const r = m.ray(x, y, -.8 * v - .6 * u, .8 * u - .6 * v, 41, 17.7)
        side = max(side, .8 * l, .8 * r)
        weak = max(weak, .8 * min(l, r))
      }
    }
    const k = Math.round((t + flight) / DT)
    if (k <= H && k > 0) {
      const list = this.forecast.points[k]
      if (list.length) {
        let l = left, r = right
        for (let j = 0; j < list.length; j++) {
          const p = list[j], ax = p.x - x, ay = p.y - y
          const along = ax * u + ay * v
          if (abs(along) > 28) continue
          const across = ax * v - ay * u
          if (abs(across - 25) < 22) l *= .24
          if (abs(across + 25) < 22) r *= .24
        }
        side = .37 * side + .63 * max(l, r)
        weak = min(weak, min(l, r))
      }
    }
    const pressure = clamp((222 - d) / 93, .28, 1) * max(.31, 1 - delay * 2.7)
    const corner = max(0, 23 - back), locked = max(0, 26 - side)
    return pressure * ((.85 + .072 * locked) * locked + .89 * max(0, 23 - weak) +
      corner * (1.25 + .036 * locked) + .024 * sq(corner) + .034 * (38 - side) * (27 - min(weak, 27)))
  }

  // Estimate the cost of walking into a loaded gun, including shots which do
  // not exist yet. The exact flight of real projectiles is handled separately.
  private position(q: State, t: number) {
    const me = this.me, guide = this.guide, aim = this.plan.aim
    const x = q.x, y = q.y
    let penalty = 0, opportunity = 0
    const winding = me.power === 'rail' ? .45 : me.power === 'laser' ? .35 : 0
    const ownReady = (this.plan.fire ? (me.power === 'rapid' ? .13 : .46) : this.readyIn) + winding - t
    const immunity = this.aura - t
    const concealed = this.stealth - t > .08 && !this.plan.fire
    let routeDistance = dist(q, guide)
    if (this.nextBend && routeDistance < 86 && this.maze.sees(q, this.nextBend, 20.8)) {
      routeDistance = min(routeDistance, dist(q, this.nextBend) - this.extraLength + 3.5)
    }
    const nav = this.goalDist - routeDistance
    let track = 0, advance = this.wantFight ? 1.13 : 1.16
    const routeFace = this.heading
    if (this.controlSpace && immunity < .44 && !concealed) {
      const mobility = this.maze.room(x, y)
      opportunity += mobility * (guide.item ? .71 : me.shield ? .48 : 1.01)
      const destination = guide.item ? this.maze.at(guide) : this.goal ? this.maze.at(this.goal) : -1
      const trap = this.maze.pocket(x, y, destination)
      if (trap) penalty += trap * (me.shield ? 68 : guide.item ? 109 : 154)
    }
    let align = -11 * dotDiff(q.a, routeFace)
    if (!this.wantFight && nav > 10) align *= .65
    let engaged = 0
    if (this.settling) return -.035 * dist(me, q) + .1 * this.maze.room(q.x, q.y)
    for (let i = 0; i < this.enemies.length; i++) {
      const e = this.enemies[i]
      if (e.d > 395 && !this.seekCover || (e.car.camo && e.car.camo.left < 4.3)) continue
      if (this.seekCover && (e.car.power === 'rail' || e.car.power === 'laser' && e.vis) && !e.car.charging && this.protected < .5) {
        const delta = abs(cos(q.a - e.bearing))
        penalty += 65 * delta * delta * max(.3, 1 - t)
      }
      const ahead = min(t, e.moving, .24)
      const ex = e.x + e.vx * ahead, ey = e.y + e.vy * ahead
      const dx = ex - x, dy = ey - y
      const r2 = dx * dx + dy * dy
      if (r2 > 298 * 298) continue
      const d = sqrt(r2)
      if (d < 49) penalty += 2.9 * (49 - d) + 8 * max(0, 37 - d)
      const open = this.maze.clear(x, y, ex, ey, 4.8)
      if (!open && d > 167) continue
      const a = atan(dy, dx), en = e.car
      const hisTurn = abs(diff(en.angle, a + PI))
      const mine = abs(diff(q.a, a))
      const risky = e.immune > t + .03 || (en.kit && en.kit.type !== 'camo')
      const soft = me.shield && !en.shield && !risky
      const armored = immunity > .13 || concealed
      // A concealed hull can still expose the barrel or the outside track at a corner.
      let exposure = open ? 1 : 0, barrel = false
      if (!open && d < 151) {
        barrel = this.maze.clear(ex, ey, x + 23.7 * q.c, y + 23.7 * q.s, 5.65)
        if (barrel) exposure = .85
        else if (d < 126) {
          const gain = 14.5 / max(1, d)
          if (this.maze.clear(ex, ey, x - dy * gain, y + dx * gain, 5.4) ||
              this.maze.clear(ex, ey, x + dy * gain, y - dx * gain, 5.4)) exposure = .66
        }
      }
      const turnBudget = min(1.87, t * (abs(en.steer) > .5 ? 3.51 : 2.38))
      const alignDelay = max(0, (hisTurn - min(.52, 16 / max(d, 24)) - turnBudget) / TURN)
      const delay = max(alignDelay, e.cd - t, 0)
      const timing = max(0, (mine - .13) / TURN, ownReady)
      const radial = (e.vx * dx + e.vy * dy) / max(d, 1)
      const winTime = timing + max(.025, (d - 44) / clamp(140 - radial * .62, 95, 210))
      const canWin = open && winTime + .032 < delay && !risky && !en.shield && mine < .65
      const driveIn = this.driveIn && e === this.goal
      const force = (armored || soft || canWin) && !risky
      const avoid = (risky || (en.shield && !me.shield) || ownReady > .49 || winding > 0 && !this.plan.fire) && !armored
      if (winding && !armored && !this.plan.fire && open && delay < .38)
        penalty += .78 * max(0, 203 - d) + (me.power === 'rail' ? 27 : 0)
      // A short window at a corner is worth taking, including a shot at
      // a protruding barrel when neither tank center can see the other.
      if (d < 158 && ownReady < .18 && t < .62 && e.immune < t + .1 &&
          mine < .88 && !en.camo && !me.charging && me.power !== 'mine') {
        const along = q.c * dx + q.s * dy
        const lateral = q.c * dy - q.s * dx
        const gun = en.angle - q.a
        const bore = along + 21.8 * cos(gun)
        const cross = abs(lateral + 21.8 * sin(gun))
        const face = abs(lateral)
        const aligned = face < 21 || cross < 7.4
        if (aligned) {
          const reach = this.maze.ray(x, y, q.c, q.s, d + 29)
          let eta = 1.6, chance = 0
          if (reach > 28.3 && reach > along - 13 && face < 20) {
            eta = max(0, along - 44) / 140
            chance = clamp((20 - face) * .081, 0, 1)
          }
          if (reach > 28.3 && reach > bore - 3 && cross < 6.6) {
            eta = min(eta, max(0, bore - 33) / 140)
            chance = max(chance, .92 * clamp((6.6 - cross) * .33, 0, 1))
          }
          const fireIn = max(0, ownReady)
          const cost = (1 - t * 1.37) * (1 - fireIn * 3.9)
          const first = delay > eta + fireIn + .025 || armored || soft
          if (chance > 0) {
            const gain = 48 + 134 * sq(max(0, 1 - eta * 2.5))
            opportunity += cost * gain * chance * (first ? 1.48 : delay > .095 ? 1.1 : .71)
            // Preserve a short firing window even when later positions on
            // that route would be poor if the opponent survived the shot.
            if (eta < .4 && fireIn < .105 && !risky && t < .58 && !q.hit) {
              const edge = clamp(.44 + (delay - fireIn - eta) * 3.3, .13, 1)
              const reach = clamp(1.2 - eta * 2.43, .18, 1)
              const value = (armored || soft ? 1 : edge) * reach * chance *
                (1 - t * .92) * (1 - fireIn * 5.3) * (en.shield ? 51 : 156)
              if (value > q.strike) {
                q.cost -= value - q.strike
                q.strike = value
              }
            }
          }
        }
      }
      // A pursuer can close part of the remaining distance while we
      // turn away. Compare both barrels at the next trigger opportunity.
      if (t < .69 && d < 162 && !risky && !armored && !soft && !en.camo && !en.charging) {
        const headStart = clamp((timing - delay + .075) * 3.5, 0, 1)
        const gunTurn = max(0, mine - .21)
        const aimErr = clamp(gunTurn * .85, 0, 1)
        const run = clamp((t - .05) * 102 + radial * ahead, 0, 31)
        const pursuit = clamp(1 - max(0, hisTurn - turnBudget - .15) * .75, 0, 1)
        const arrival = d - run * pursuit * .71 + delay * 108
        const pressure = clamp((143 - arrival) / 69, 0, 1)
        const weight = max(.14, 1 - t * .87) * (q.strike > 61 ? .33 : 1)
        if (exposure > 0 && !canWin) {
          const weak = clamp((115 - arrival) / 53, 0, 1)
          const soon = clamp(1 - max(0, e.cd - t) * 3, 0, 1)
          penalty += weight * exposure * (pressure * (29 + 102 * aimErr) +
            weak * soon * (71 * aimErr + 52) * headStart)
          if (mine > 1.05 && d < 118 && e.cd < .44)
            penalty += weight * exposure * (118 - d) * min(1.7, mine - .86)
        } else if (!open && d < 110 && e.route < 213 && mine > .45) {
          penalty += weight * min(1, mine - .42) * (110 - d) * .95
        }
        if (open && !en.shield && !this.isolated && ownReady < .11 && mine < .66 &&
            e.heat > .14 && (delay > .08 || e.facing > .89) && !this.plan.fire) {
          const approach = q.throttle * cos(mine)
          const lead = clamp((delay - timing + .12) * 3.3, 0, 1)
          opportunity += weight * lead * (1 - mine * .87) *
            (24 + 35 * approach + .52 * (148 - d))
        }
      }
      if (exposure > 0) {
        if (d < 244) engaged++
        const room = d + min(.59, delay) * 132
        const safe = avoid ? 195 : soft ? 69 : en.power === 'rapid' || en.power === 'scatter' ? 161 :
          me.ammo < 2 ? 137 : driveIn ? 96 : ownReady > .23 ? 126 : 112
        if (!armored) {
          const threat = max(0, safe - room)
          if (!force && open && d < 229 && !en.camo && delay < .3) {
            const crowded = this.maze.hall[this.maze.at(q)]
            const entering = !e.vis && e.heat < .31
            if (entering && d < 152 && !en.shield && ownReady > -.25)
              penalty += max(0, 152 - d) * (mine > .32 || ownReady > .07 ? 1.45 : .66)
            if (this.isolated && e === this.goal && !en.shield) {
              const risk = max(0, 161 - room)
              penalty += risk * 1.32 + .066 * sq(risk) + (entering || crowded ? 52 : 18)
            }
          }
          const danger = threat * .94 + .093 * sq(max(0, threat - 13))
          if (!force && exposure > .75 && d > 32 && d < 204 && delay < .34 &&
              (t < .65 || e === this.goal && t > 1.01)) {
            penalty += this.escapeRoom(q, dx, dy, d, t, delay) * exposure * (t < .65 ? 1.03 : .61)
          }
          if (open && !force && d < 229 && delay < .21) {
            const shaft = this.maze.hall[this.maze.cell(x, y)]
            if (shaft && (shaft === 15 || (shaft === 5 ? abs(dx) : abs(dy)) > d * .8)) {
              penalty += (shaft === 15 ? 72 : 32) * (1 - delay * 3)
            }
          }
          penalty += (canWin ? .09 : exposure) * danger
          if (en.camo) penalty += max(0, 182 - d) * 1.3
          if (barrel && mine > .28 && !soft) penalty += max(0, 139 - room) * 1.27
          if (!soft && room < 115 && !canWin && t < .53 && delay < .13) {
            const closing = q.throttle * (q.c * dx + q.s * dy) / max(d, 1)
            penalty += exposure * max(0, closing) * min(52, 1.74 * (115 - room))
          }
        }
        if (this.wantFight && e === this.goal) {
          advance = force ? 1.84 : avoid ? -.12 : open ? (driveIn ? 1.65 : 1.03) : .81
          const useful = force ? 55 : avoid ? 187 : max(74, 119 - delay * 115)
          opportunity += clamp(e.d - d, -89, 100) * .24 - .28 * max(0, useful - d)
          if ((force || driveIn) && d < 150 && timing < .24 && open)
            opportunity += (150 - d) * .58 + 31
          if (open && mine < .46 && ownReady < .26 && d < 170 && !avoid) {
            opportunity += max(0, q.throttle) * 20
            if (d < 122 && delay > .08 && !en.shield) opportunity += 19 * (1 - mine / .46)
          }
        }
        if (open && !risky && (e === this.goal || e.car.id === aim.tank || d < 144)) {
          const weight = (d < 115 && ownReady < .18 ? 84 : d < 160 ? 65 : 37) * (this.wantFight || d < 158 ? 1 : .44) *
            (ownReady > .52 ? .46 : 1)
          track = max(track, weight * (.54 + .46 * cos(mine) + .57 * max(0, 1 - mine / .56)))
        }
      } else if (!armored && !soft && d < 110 && delay < .32) {
        penalty += .66 * (110 - d)
        if (d < 94 && timing > .09) penalty += 1.92 * (94 - d)
      }
    }
    if (engaged > 1 && immunity < .35 && !concealed) penalty += (engaged - 1) * 33
    for (const a of this.friends) {
      const d2 = sq(x - a.x) + sq(y - a.y)
      if (d2 < 109 * 109) {
        const gap = sqrt(d2)
        penalty += .72 * (109 - gap) + 1.25 * max(0, 61 - gap)
        const fwd = (x - a.x) * cos(a.angle) + (y - a.y) * sin(a.angle)
        if (fwd > 0 && fwd * fwd > d2 - 31 * 31 && a.cooldown < t + .14 && immunity < .13)
          penalty += 36 * max(.15, 1 - t)
      }
    }
    if (aim.tank >= 0 && !this.plan.fire) {
      const urgent = this.me.power === 'rail' || this.me.power === 'laser' ||
        (this.me.power === 'homing' && this.me.powerTime < 9)
      const w = min(1, aim.value * 2.45) * (urgent ? 125 : guide.item ? 17 : this.closing && ownReady < .1 ? 70 : 36) *
        max(.14, 1 - t * 1.2)
      const off = abs(diff(aim.angle, q.a))
      align += w * (.32 * cos(off) + .68 * max(0, 1 - off / .63))
    }
    if (track > 22) align += 9 * dotDiff(q.a, routeFace)
    if (guide.item && dist(q, guide) < 26 && guide.route < 101) opportunity += 49
    return nav * advance + track + align + opportunity - penalty
  }


  // Partial trajectories can look attractive until the next crossing shot.
  // Keep some room at their ends so the beam also retains escape directions.
  private preview(q: State, k: number) {
    if (k + 3 > H) return 0
    let cost = 0
    // Preserve lateral movement before a fixed beam is evaluated, even
    // when its firing instant is still several search layers away.
    for (const b of this.forecast.lit) {
      const left = b.ticks / 120 - k * DT
      if (left <= 0 || this.protected > b.ticks / 120) continue
      const dx = q.x - b.x, dy = q.y - b.y
      const along = clamp(dx * b.u + dy * b.v, 0, b.d)
      const off = len(dx - along * b.u, dy - along * b.v)
      if (off > 34 + b.r) continue
      const sideways = abs(q.s * b.u - q.c * b.v)
      const reach = SPEED * left * min(1, sideways + left * 1.75 * sqrt(max(0, 1 - sideways * sideways)))
      const deficit = max(0, 19 + b.r - off - .87 * reach)
      cost += (1.52 * sq(deficit) + .081 * sq(max(0, 25 + b.r - off))) *
        (this.me.shield && !q.hit ? .25 : 1)
    }
    if (this.aura > k * DT + .4) return cost
    if (this.seeker.shot && k * STEP < this.seeker.end && q.hits <= 18) {
      const dx = q.x - q.hx, dy = q.y - q.hy
      const d = len(dx, dy)
      if (d < 142) {
        // The turn radius at full steering is about 46 px. Move across
        // the nose of the missile and toward the inside of its turn.
        const ahead = dx * q.hu + dy * q.hv
        const side = abs(dx * q.hv - dy * q.hu)
        const parallel = q.throttle * (q.c * q.hu + q.s * q.hv)
        const threat = clamp((ahead + 15) / 42, 0, 1) * clamp((142 - d) / 67, 0, 1)
        cost += threat * (.058 * sq(max(0, 48 - side)) + .019 * sq(max(0, 75 - d)) +
          max(0, parallel) * 47 + 25 * abs(q.c * q.hu + q.s * q.hv))
      }
    }
    for (let j = k + 3; j <= min(H, k + 6); j += 3) {
      const list = this.forecast.points[j], x = q.x, y = q.y
      const far = j - k === 6
      const wx = x + (far ? 16 : 8) * q.throttle * q.c
      const wy = y + (far ? 16 : 8) * q.throttle * q.s
      for (let i = 0; i < list.length; i++) {
        const p = list[i], rx = p.x - x, ry = p.y - y
        if (rx * rx + ry * ry > 4356) continue
        const d = len(rx, ry), predicted = len(p.x - wx, p.y - wy)
        const least = min(d, predicted)
        if (least > 51) continue
        const reach = abs(rx * q.c + ry * q.s) / max(1, d)
        cost += (far ? .18 : 1) * (.013 * sq(51 - least) +
          .078 * sq(max(0, 30 - .6 * d - .4 * predicted)) +
          .1 * sq(max(0, (far ? 18 : 24) - d)) * reach)
      }
    }
    return cost
  }

  private remember(end: State, depth: number, period: number) {
    this.rememberedGas.length = this.rememberedSteer.length = depth
    let cur: State | undefined = end
    for (let j = depth - 1; j >= 0 && cur; j--) {
      this.rememberedGas[j] = cur.throttle
      this.rememberedSteer[j] = cur.turn
      cur = cur.parent
    }
    this.memoryPeriod = period
    this.routeTick = this.tick
  }
  private recall(depth: number) {
    if (this.tick - this.routeTick > 47 || !this.rememberedGas.length) return undefined
    const q = this.warm.init(this.me), me = this.me
    const shift = this.tick - this.routeTick, shooting = this.plan.fire && !this.plan.burst && me.power !== 'mine'
    if (shooting && (me.power === 'laser' || me.power === 'rail')) return undefined
    const n = this.rememberedGas.length - 1, period = this.memoryPeriod
    const offset = min(n, Math.floor(shift / period))
    q.gas = this.rememberedGas[offset]
    q.steer = this.rememberedSteer[offset]
    q.cost += (q.gas * this.lastGas < 0 ? 2.1 : 0) + .83 * abs(q.steer - this.lastSteer)
    for (let k = 1; k <= 3 * depth; k++) {
      const j = min(n, Math.floor((shift + (k - 1) * STEP + 3) / period))
      const x = q.x, y = q.y, startAngle = q.a, a = this.rememberedSteer[j], g = this.rememberedGas[j]
      q.throttle = g; q.turn = a
      let da = a * TURN * DT
      if (k === 1 && shooting) da += diff(this.plan.angle, me.angle) - a * TURN / 120
      const left = period - (shift + (k - 1) * STEP) % period
      let blocked = 0
      if (left < STEP) {
        const first = min(n, Math.floor((shift + (k - 1) * STEP) / period))
        const second = min(n, first + 1)
        const turn1 = this.rememberedSteer[first], turn2 = this.rememberedSteer[second]
        const da1 = (turn1 * left - (k === 1 && shooting ? turn1 : 0)) * TURN / 120 +
          (k === 1 && shooting ? diff(this.plan.angle, me.angle) : 0)
        const da2 = turn2 * (STEP - left) * TURN / 120
        blocked = drive(q, this.maze, da1, this.rememberedGas[first] * .9 * left, k <= 9) +
          drive(q, this.maze, da2, this.rememberedGas[second] * .9 * (STEP - left), k <= 9)
        da = da1 + da2
      } else blocked = drive(q, this.maze, da, g * SPEED * DT, k <= 9)
      if (blocked > .015) {
        q.cost += (.24 + .59 * sqrt(blocked)) * (k < 12 ? 1.4 : .65)
        q.blocked++
      }
      this.danger(q, k, x, y, q.a - startAngle)
      if (!(k % 3)) {
        const pos = this.position(q, k * DT)
        q.cost -= pos * (k === 3 ? .32 : .135)
        q.score = pos * max(.37, 1 - k * DT * .34) - q.cost
      }
    }
    return q
  }

  private search(): State {
    const me = this.me, f = this.forecast, guide = this.guide
    const imminent = f.near <= .83
    const avoid = f.near <= 1.65
    let crowd = 0
    for (const e of this.enemies) if (e.d < 280) crowd++
    const crowded = !!this.seeker.shot || f.size > 244 || crowd > 1 || this.game.bullets.length > 27
    const depth = avoid ? (imminent ? (crowded ? 8 : 9) : 11) : this.focus ? 5 : 4
    const width = f.size > 450 || crowd > 2 || (this.seeker.shot && f.size > 180) ? 6 : imminent ? (crowded ? 8 : 11) : avoid ? 7 : this.focus ? 6 : 4
    this.field.depth = 0
    if (avoid && f.size > 21 && f.size < 438 && this.aura < .41 && !this.seeker.shot) {
      this.field.prepare(f, 10)
    }
    this.committed = 18
    const backup = avoid ? this.recall(depth) : undefined
    while (this.saved.length < depth * width) this.saved.push(new State())
    const count = 2 * width * 12
    while (this.swarm.length < count) this.swarm.push(new State())
    let prev = [this.swarm[0].init(me)]
    const trial: State[] = []
    const special = this.plan.aim
    const shooting = this.plan.fire && !this.plan.burst && me.power !== 'mine'
    const stunned = shooting && (me.power === 'rail' || me.power === 'laser')
    const home = guide.facing + (guide.invert ? PI : 0)
    const facing = special.tank >= 0 && !this.plan.fire && special.value > (guide.item ? .43 : .21)
      ? special.angle : home
    for (let depthIndex = 0; depthIndex < depth; depthIndex++) {
      const first = depthIndex === 0
      const time = (depthIndex + 1) * DT * 3
      const base = (1 - (depthIndex & 1)) * width * 12
      trial.length = 0
      let best = -Infinity
      for (let i = 0; i < prev.length; i++) {
        const p = prev[i]
        const settle = Math.round(p.a / (PI / 2)) * (PI / 2)
        const attack = !shooting && this.goal && this.goal.d < 164 && depthIndex < 3 &&
          this.readyIn < time + .12 && (this.goal.vis || this.goal.gunOpen)
        const parallel = !attack && avoid && (depthIndex > 1 || this.maze.hall[this.maze.at(p)]) &&
          abs(settle - p.a) < .56 && (depthIndex > 0 || !this.focus || this.plan.fire)
        let heading = parallel ? settle : facing
        if (attack && this.goal && depthIndex) {
          const e = this.goal
          const lead = min(time, e.moving, .19)
          heading = atan(e.y + e.vy * lead - p.y, e.x + e.vx * lead - p.x)
        }
        const targetTurn = clamp(diff(heading, p.a) / (TURN * DT * 3), -1, 1)
        const choices = abs(targetTurn) > .98 || abs(targetTurn) < .04 ? 9 : 12
        for (let j = 0; j < choices; j++) {
          const gas = j % 3 - 1, steer = j >= 9 ? targetTurn : ((j / 3) | 0) - 1
          const q = this.swarm[base + trial.length].copy(p)
          q.parent = first ? undefined : p
          q.turn = steer; q.throttle = gas
          if (first) {
            q.gas = gas; q.steer = steer
            q.cost += (gas * this.lastGas < 0 ? 2.1 : 0) + .83 * abs(steer - this.lastSteer)
          }
          if (gas === 0 && abs(steer) < .001) q.cost += .56
          const step = gas * SPEED * DT
          for (let part = 1; part <= 3; part++) {
            const k = depthIndex * 3 + part
            const ox = q.x, oy = q.y, startAngle = q.a
            let da = steer * TURN * DT
            if (k === 1 && shooting) da += diff(this.plan.angle, me.angle) - steer * TURN / 120
            if (!stunned || k > (me.power === 'rail' ? 9 : 7)) {
              const blocked = drive(q, this.maze, da, step, k <= 9)
              if (blocked > .015) {
                q.cost += (.24 + .59 * sqrt(blocked)) * (time < .6 ? 1.4 : .65)
                q.blocked++
              }
            }
            if (avoid || this.pending.active || this.game.mines.length) this.danger(q, k, ox, oy, q.a - startAngle)
          }
          if (q.cost > 32000 && best > -24000) continue
          const pos = this.position(q, time)
          q.cost -= pos * (first ? .32 : .135)
          q.score = pos * max(.37, 1 - time * .34) - q.cost
          if (avoid && depthIndex < depth - 1) {
            q.score -= this.preview(q, depthIndex * 3 + 3)
            if (this.field.depth && !q.hit)
              q.score -= this.field.estimate(q, depthIndex + 1) * (me.shield ? .27 : .88)
          }
          if (q.score > best) best = q.score
          trial.push(q)
        }
      }
      trial.sort((a, b) => b.score - a.score)
      if (depthIndex === depth - 1) {
        const chosen = trial[0]
        const age = this.tick - this.routeTick
        if (backup && !backup.hit) {
          const press = this.closing && this.readyIn < .13 && this.plan.aim.value > .55
          const bias = press ? 5 : f.near < .28 && age < this.memoryPeriod ? (backup.margin > 2 ? 47 : 22) : 10
          if (backup.score + bias > chosen.score && (age < this.memoryPeriod || chosen.hit || backup.score > chosen.score + 21)) {
            this.committed = this.memoryPeriod - age % this.memoryPeriod
            return backup
          }
        }
        this.remember(chosen, depth, 18)
        return chosen
      }
      prev = []
      for (let j = 0; j < trial.length && prev.length < width; j++) {
        const q = trial[j]
        if (q.score < best - 5000 && prev.length) break
        let unique = true
        for (let i = 0; i < prev.length; i++) {
          const p = prev[i]
          if (sq(q.x - p.x) + sq(q.y - p.y) < (first ? 48 : 135) &&
              abs(diff(q.a, p.a)) < (first ? .28 : .43)) {
            unique = false; break
          }
        }
        if (unique) prev.push(this.saved[depthIndex * width + prev.length].copy(q))
      }
    }
    return prev[0]
  }

  // A second, finer search only when the regular plan predicts an impact.
  // Ignore the target for a moment. Try to preserve a corridor of escape
  // with short turns, including turns that finish parallel to a wall.
  private rescue(main: State) {
    const f = this.forecast, me = this.me
    const width = f.size > 280 ? 8 : 13
    const steps = min(11, max(6, Math.ceil(main.impact * 10) + 3))
    const bank = width * 18
    while (this.emergencyPaths.length < width * steps) this.emergencyPaths.push(new State())
    while (this.scratch.length < bank * 2) this.scratch.push(new State())
    const pool = this.scratch, candidates: State[] = []
    let front = [pool[0].init(me)]
    const firing = this.plan.fire && me.power !== 'mine'
    for (let layer = 0; layer < steps; layer++) {
      const base = (1 - (layer & 1)) * bank
      candidates.length = 0
      let bestFail = -1
      for (const p of front) {
        const axis = Math.round(p.a * 2 / PI) * PI / 2
        const turn = clamp((axis - p.a) / (TURN * DT * 2), -1, 1)
        const extra = abs(turn) < .97 && abs(turn) > .035
        const actions = layer < 2 && !this.seeker.shot ? 18 : 12
        for (let j = 0; j < actions; j++) {
          const gas = j < 12 ? j % 3 - 1 : (j & 1 ? .52 : -.52)
          const steer = j >= 12 ? ((j - 12) >> 1) - 1 :
            j < 9 ? ((j / 3) | 0) - 1 : extra ? turn : (p.a < axis ? .46 : -.46)
          const q = pool[base + candidates.length].copy(p)
          q.parent = layer ? p : undefined
          if (!layer) { q.gas = gas; q.steer = steer }
          q.throttle = gas; q.turn = steer
          for (let i = 1; i <= 2; i++) {
            const k = layer * 2 + i
            const ox = q.x, oy = q.y, startAngle = q.a
            let da = steer * TURN * DT
            if (k === 1 && firing) da += diff(this.plan.angle, me.angle) - steer * TURN / 120
            const hit = drive(q, this.maze, da, gas * SPEED * DT, k < 10)
            if (hit > .02) q.cost += .3 * sqrt(hit)
            this.danger(q, k, ox, oy, q.a - startAngle, true)
            if (q.hit) break
          }
          if (q.hit) {
            const v = q.impact + .001 * q.margin
            if (v > bestFail) { bestFail = v; this.escape.copy(q) }
          } else {
            q.score = -q.cost - .6 * this.preview(q, layer * 2 + 2)
              - .72 * this.field.estimate(q, Math.round((layer + 1) * (2 / 3)))
              + min(9, q.margin) * 1.8 + .18 * this.maze.room(q.x, q.y)
            candidates.push(q)
          }
        }
      }
      if (!candidates.length) return this.escape.impact > main.impact + .045 ? this.escape : undefined
      candidates.sort((a, b) => b.score - a.score)
      if (layer + 1 === steps) {
        this.remember(candidates[0], steps, 12)
        return candidates[0]
      }
      front = []
      for (const q of candidates) {
        let ok = true
        for (const p of front) {
          if (sq(q.x - p.x) + sq(q.y - p.y) < 43 && abs(q.a - p.a) < .255) { ok = false; break }
        }
        if (ok) front.push(this.emergencyPaths[layer * width + front.length].copy(q))
        if (front.length >= width) break
      }
    }
    return undefined
  }

  private useKit() {
    const kit = this.me.kit, e = this.goal
    if (!kit) return false
    if (kit.type === 'camo') {
      return !!e && (e.route < 445 || this.game.bullets.some(b =>
        b.kind === 'homing' && b.owner !== this.me.id && dist(b, this.me) < 235))
    }
    if (this.aura > .25) return false
    if (kit.type === 'aegis' && this.game.tanks.some(t => t.charging && t.charging.left < .14))
      return true
    return !!e && ((e.vis && e.d < (kit.type === 'aegis' ? 147 : 212)) ||
      (this.forecast.near < .18 && this.forecast.heavy > 6))
  }

  override decide(ctx: PlayerContext): Decision {
    const game = ctx.observe(), me = game.self
    this.game = game
    this.me = me
    if (!this.maze) this.maze = new Arena(game.map)
    this.tick = ctx.tick
    this.time = ctx.tick / 120
    this.readyIn = ready(me, this.time)
    this.assess()
    this.seekCover = this.enemies.some(e => (e.car.power === 'rail' || e.car.power === 'laser' && e.vis) && e.cd < .66 && !e.car.charging)
    this.seeker.locate(this.maze, game, ctx.tick)
    this.forecast.set(this.maze, game, me, this.seeker.shot)
    this.protected = me.aegis ?? 0
    this.aura = max(this.protected, me.magnet ?? 0)
    this.stealth = me.camo?.left ?? 0
    let use = this.useKit()
    if (use && me.kit) {
      if (me.kit.type === 'aegis') this.protected = this.aura = 3
      if (me.kit.type === 'magnet') this.aura = 5
      if (me.kit.type === 'camo') this.stealth = 5
    }
    if (me.charging) {
      const ticks = max(1, min(8, Math.round(me.charging.left * 120)))
      return { segments: [{ ticks, use: use ? 'once' : undefined }] }
    }
    this.guide = this.navigate()
    this.goalDist = dist(me, this.guide)
    this.pending.clear()
    if (this.stealth < .13 && this.aura < .6) {
      for (const e of this.enemies) this.pending.add(this.maze, me, e)
    }
    this.heading = this.guide.facing + (this.guide.invert ? PI : 0)
    this.controlSpace = this.enemies.some(e => e.d < 255 && (e.vis || e.route < 312))
    this.plan = this.firing()
    const target = this.goal
    this.driveIn = !!target && me.power !== 'rail' && me.power !== 'laser' && (target.immune < .45 && !target.car.shield &&
        (this.readyIn < .24 || this.plan.fire || me.shield || this.aura > .38) &&
        target.heat > .16 && me.ammo >= 1 && !target.car.camo)
    this.focus = this.enemies.some(e => e.d < 192 || (e.vis && e.d < 285))
    this.closing = this.enemies.some(e => e.d < 116 && (e.vis || e.d < 78))
    let q = this.search()
    if (q.hit && (!me.shield || (q.hit & (q.hit - 1))) && q.impact < 1.06 && !me.charging && !this.plan.burst &&
        !(this.plan.fire && (me.power === 'laser' || me.power === 'rail'))) {
      const dodge = this.rescue(q)
      if (dodge) {
        q = dodge
        if (dodge.hit) this.routeTick = -100
        this.committed = 3
      }
    }
    if (me.kit && (me.kit.type === 'aegis' || me.kit.type === 'magnet') && q.hit) use = true
    let ticks = this.closing || this.forecast.near < .24 ? 3 :
      this.focus || this.forecast.near < .94 ? 5 : 9
    if (me.cooldown > .009 && me.cooldown * 120 <= ticks + 1) ticks = max(1, Math.ceil(me.cooldown * 120) - 1)
    const plan = this.plan
    ticks = min(ticks, this.committed)
    if (q.hit && plan.fire && !plan.burst && plan.aim.range > 86 && this.aura < .4 &&
        this.forecast.near < .38 && !me.shield) plan.fire = false
    const steer = q.steer
    if (plan.aim.tank >= 0 && !plan.fire && me.cooldown < .12 && this.forecast.near > .24) {
      const turn = diff(plan.aim.angle, me.angle)
      if (turn * steer > 0 && abs(turn) < TURN / 120 * ticks * abs(steer))
        ticks = min(ticks, max(1, Math.round(abs(turn) / (TURN / 120 * abs(steer)))))
    }
    const throttle = q.gas
    this.lastGas = throttle
    this.lastSteer = steer
    const seg: DecisionSegment = { ticks, steer, throttle }
    if (use) seg.use = 'once'
    if (plan.fire) {
      this.lastShotAt = this.time
      this.oldAim = plan.angle
      seg.fire = 'once'
      if (!plan.burst && me.power !== 'mine') {
        seg.steer = clamp(diff(plan.angle, me.angle) * 120 / TURN, -1, 1)
        if (ticks > 1) {
          seg.ticks = 1
          return { segments: [seg, { ticks: ticks - 1, steer, throttle }] }
        }
      }
    }
    return { segments: [seg] }
  }
}
