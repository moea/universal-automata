/** The clock, loader and one-line transducer at the interface of §4.3.
 * Port of lean/Strong/serial_example.py. Index zero of the five tape bits is
 * position -2. Both sides have explicit width two, including any blank cells.
 * Slots 0–1280 contain the first command and its entire output burst.
 */
export const LAST = 1280
export const COMMAND = 1024
export const WRITE = 561
export const READ = 1073
export const LAG = 42
export const example = [1, 0, 0, 1, 1] as const

// Neary & Woods, Table 16, using the pinned machine's convention b=1.
// Within each row the column is the zero-based interpreter state.
const u15 = [
  'cR1 bR2 cL6 cL5 bR0 bL3 cL7 bL8 cR0 bL10 cR11 cR12 cL1 cL2 cR13',
  'bR0 bR0 cL4 bL4 bL3 bL3 bL6 bL6 bL9 - bR13 bR11 bR11 cR14 bR13',
].map(line => line.split(' '))

export interface Trace {
  readonly writes: Uint8Array
  readonly echo: Uint8Array
  readonly replies: Uint8Array
  readonly probes: Uint8Array
  readonly samples: Uint8Array
  readonly sources: number[][]
  readonly instruction: string
  readonly left: boolean
  readonly nextScan: number
  readonly output: number[]
  readonly halt: boolean
}

export function simulate(bits: readonly number[], state: number): Trace {
  const n = LAST + 1
  const writes = new Uint8Array(n), echo = new Uint8Array(n)
  const replies = new Uint8Array(n), probes = new Uint8Array(n), samples = new Uint8Array(n)
  const sources = Array.from({length:n}, (): number[] => [])
  writes[0] = 1
  const word = [1, bits[1], bits[3], 1, bits[0], bits[4]]
  word.forEach((v, i) => { writes[WRITE + i * 12] = v })
  const instruction = u15[bits[2]][state]
  const left = instruction[1] === 'L'
  let mode: 'done'|'stop'|'seek'|'first'|'run'|'tail'|'pad' = 'done'
  let enabled = false, wait = 0, held = 0, carry = 0, saved = 0
  let nextScan = bits[2]
  const partial: number[] = []
  let halt = false
  for (let t = 0; t < n; t++) {
    const phase = t % 12
    const clock = phase === 4 || phase === 8
    const query = clock || phase === 3 || phase === 5
    probes[t] = +query
    replies[t] = +(query && !echo[t])
    if ((phase === 9 || phase === 11) && wait === 6 && held) writes[t] = 1
    if (enabled && clock && !replies[t]) {
      wait = phase === 8 ? 6 : 12
      if (instruction === '-') {
        mode = 'stop'
        halt = true
      } else {
        carry = +(instruction[0] === 'b')
        mode = 'seek'
      }
    } else if (wait > 0) {
      wait--
    } else {
      wait = 11
      held = 0
      const bit = 1 - replies[t]
      if (mode === 'seek' && bit) mode = 'first'
      if (mode === 'first' || mode === 'run' || mode === 'tail' || mode === 'pad') {
        samples[t] = 1
        const field = partial.length
        if (mode !== 'first') {
          if (field === 0) held = 1
          else if (mode !== 'pad') {
            if ((field === 1) !== left) held = carry
            else if (mode === 'run' && partial[0]) held = bit
          }
        }
        partial.push(bit)
        if (field === 2) {
          const near = partial[left ? 1 : 2], far = partial[left ? 2 : 1]
          if (mode === 'first') {
            nextScan = near
            saved = far
            mode = 'run'
          } else if (mode === 'run') {
            carry = saved
            saved = far
            if (!partial[0]) mode = 'tail'
          } else mode = mode === 'tail' ? 'pad' : 'done'
          partial.length = 0
        }
      }
    }
    if (t === 512) enabled = true
    if (writes[t]) {
      for (let d = 1; t + d <= LAST; d *= 2) {
        sources[t+d].push(t)
        echo[t+d] ^= 1
      }
    }
  }
  const output = Array.from({length:12}, (_,i) => writes[READ+LAG+12*i])
  return {writes, echo, replies, probes, samples, sources, instruction, left, nextScan, output, halt}
}

/** Q = 2^176. Over F₂ the Q-th power of the two shifts is the sum of the
 * shifts by ±Q. At slot boundaries the memory component is therefore supported
 * on exact multiples of Q, and its bit indices in units of Q follow Rule 90.
 * This is the superposition of the marks, excluding any flying packets. */
export function lattice(trace: Trace) {
  let previous = new Uint8Array(2*LAST+3), next = previous.slice()
  const mid = LAST+1
  const coordinates: number[] = []
  const ends = new Uint32Array(LAST+1)
  for (let t = 0; t <= LAST; t++) {
    for (let i = -t; i <= t; i++) {
      const j = mid + i
      next[j] = previous[j-1] ^ previous[j+1] ^ (i === 0 ? trace.writes[t] : 0)
      if (next[j]) coordinates.push(i, t, 0)
    }
    ends[t] = coordinates.length / 3
    const tmp = previous
    previous = next
    next = tmp
  }
  return {positions: new Float32Array(coordinates), ends}
}

// §3.4 and §7.1. A whole infinite plane is represented by its uniform
// background and precisely the finite set of sites that differ from it.
export type Host = 453 | 461
export type Experiment = 'write' | 'absorb' | 'pass' | 'arrival' | 'idle'
export type Point = [number,number]
const H: Point[] = [[0,1],[1,0],[1,2],[2,1],[2,3],[3,2],[3,4]]
export const key = (x: number, y: number) => x + y * 4096
export function position(k: number): Point {
  const y = Math.round(k/4096)
  return [k - 4096*y, y]
}
export function evolve(host: Host, exceptions: Set<number>, background: boolean) {
  const live = (p: number) => exceptions.has(p) !== background
  const candidates = new Set<number>()
  for (const p of exceptions) {
    candidates.add(p).add(p-1).add(p+1).add(p-4096).add(p+4096)
  }
  const out = new Set<number>()
  for (const p of candidates) {
    const n = live(p-4096), s = live(p+4096), e = live(p+1), w = live(p-1)
    const count = +n + +s + +e + +w
    const code = count < 2 ? count : count === 2 ? ((n && s || e && w) ? 3 : 2) : count+1
    const born = !!(host & (1 << (code + (live(p) ? 6 : 0))))
    if (born === background) out.add(p) // background flips in both hosts
  }
  return out
}

export function physical(host: Host, mode: Experiment) {
  const transform = ([x,y]: Point): Point => host === 453 ? [x,y] : [-y-7,x-5]
  const detector = mode === 'arrival' || mode === 'idle'
  const focus = detector ? transform([-2,1]) : null
  const start = new Set<number>()
  const Y = (dx:number,dy:number) => H.map(([x,y]): Point => [dx+x,dy-y])
  const add = ([x,y]:Point) => start.add(key(x,y))
  if (detector) {
    const rows = ['01000','11110','01101','11110','01000']
    rows.forEach((row,y) => [...row].forEach((c,x) => {
      if (c === '1') add(transform([x-2,y-1]))
    }))
    if (mode === 'arrival') Y(-10,6).map(transform).forEach(add)
  } else if (mode === 'write') {
    Y(-4,5).forEach(add)
    for (const [x,y] of H) add([5-x,-4+y])
  } else {
    Y(-4,7).forEach(add)
    if (mode === 'absorb') for (let i=-10; i<=11; i++) if ((i & 3) >= 2) add([i,i])
  }
  const frames = [start]
  const max = detector ? 10 : mode === 'pass' ? 14 : 8
  for (let t = 0; t < max; t++) frames.push(evolve(host, frames[t], !!(t % 2)))
  return {frames, focus, max}
}
