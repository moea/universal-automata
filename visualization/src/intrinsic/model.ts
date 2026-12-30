// All coordinates point east (x) and south (y), including the local tile grids.
// Two-bit numbers store the horizontal output in bit 0 and the vertical in bit 1.
import witnesses from './witnesses.json'

export interface Site {
  x: number
  y: number
}
export interface Run {
  width: number
  last: number
  // Outgoing states after t steps, incoming states read in the NEXT step.
  frames: Uint8Array[]
  inputs: Uint8Array[]
}
export const operations = [
  'cross', 'forkA', 'forkB', 'andA', 'andB', 'joinA', 'joinB',
  'onlyA', 'onlyB', 'turnA', 'turnB', 'vetoA', 'vetoB',
] as const
export type Operation = (typeof operations)[number]
export const orientation = (x: number, y: number) => (x & 1) + 2 * (y & 1)
export const swap = (a: number) => ((a & 1) << 1) | (a >> 1)
export const bits = (a: number) => '' + (a & 1) + (a >> 1)
export const describe = (s: Operation) => s === 'cross' ? 'Cross' :
  s.startsWith('only') ? 'Straight' : s[0].toUpperCase() + s.slice(1, -1)

const lookup = operations.map((_, k) => [0, 1, 2, 3].map(w => {
  const a = w & 1, b = w >> 1
  return [w, a * 3, b * 3, (a & b) + b * 2, a + (a & b) * 2,
    a | b, (a | b) * 2, a, b * 2, b, a * 2, a * (1 - b) + b * 2, a + 2 * b * (1 - a)][k]
}))
export function operationResult(op: Operation, x: number, y: number, input: number) {
  const f = lookup[operations.indexOf(op)]
  return (x + y) & 1 ? swap(f[swap(input)]) : f[input]
}
// The target rule number uses the twelve isotropic classes from the intrinsic universality article, §2.3.
export function ruleBit(rule: number, [o, w, e, n, s]: readonly number[]) {
  const count = w + e + n + s
  const index = count === 2 ? (w === e ? 3 : 2) : count > 2 ? count + 1 : count
  return (rule >> (index + 6 * o)) & 1
}

export interface WaveRun extends Run {
  kinds: Uint8Array
  target: number
  start: number[]
  result: number
  r: number
  j: number
  history: number[][]
}

// Binary instance of kindAt in Universal/Macro.lean. Use horizontal-first
// names here. The parity-dependent port order is applied in operationAt.
function layout(rule: number) {
  const kinds = new Uint8Array(10_000)
  function put(x: number, y: number, k: Operation) {
    kinds[x + 100 * y] = operations.indexOf(k)
  }
  for (let z = 0; z < 2; z++) {
    const W = 2 + 2 * z, Z = 7 - 2 * z, O = 8 + 2 * z, D = 14 + 2 * z
    const N = 18 + 2 * z, E = 53 - 2 * z, S = 57 - 2 * z
    const own = 2 + 2 * z, store = 52 + 2 * z
    put(Z, own, 'turnA'); put(O, own, 'turnB')
    put(W, store, 'turnB'); put(Z, store, 'forkB')
    put(D, store, 'forkA'); put(S, store, 'forkA')
    put(D, 95 - 2 * z, 'forkB'); put(E, 95 - 2 * z, 'turnB')
    put(D, 96 + 2 * z, 'turnA'); put(N, 96 + 2 * z, 'turnB')
    for (const x of [W, O, N]) put(x, 88, 'onlyA')
    put(E, 56, 'onlyA')
  }
  for (let r = 0; r < 8; r++) {
    const a = 72 + 2 * r, T = 37 - 2 * r
    const o = r & 1, w = (r >> 1) & 1, n = r >> 2
    put(2 + 2 * w, a, 'forkB')
    put(8 + 2 * (1 - o), a, 'vetoA')
    put(18 + 2 * (1 - n), a, 'vetoA')
    put(T, a, 'turnB')
    put(T, 56, 'onlyA')
    for (let j = 0; j < 8; j++) {
      const b = 57 + 2 * j, z = j & 1, e = (j >> 1) & 1, s = j >> 2
      if (!r) {
        put(57 - 2 * s, b, 'forkB')
        put(53 - 2 * (1 - e), b, 'vetoA')
        put(7 - 2 * z, b, 'joinB')
      }
      if (ruleBit(rule, [o, w, e, n, s]) !== z) put(T, b, 'vetoA')
    }
  }
  return kinds
}

export function operationAt(wave: WaveRun, {x, y}: Site): Operation {
  const kind = wave.kinds[x + y * 100]
  return operations[kind && (x + y) % 2 ? (kind % 2 ? kind + 1 : kind - 1) : kind]
}

export function waves(target: number, start: readonly number[]): WaveRun {
  const [o, w, e, n, s] = start
  const kinds = layout(target)
  const result = ruleBit(target, start)
  const r = o + 2 * w + 4 * n, j = result + 2 * e + 4 * s
  const frames: Uint8Array[] = [], inputs: Uint8Array[] = [], history: number[][] = []
  // Wrap nine actual blocks on a torus. No forced edge pulses or guessed
  // paths. Only nonzero outputs emit messages, since every kind sends 00 to 00.
  const symbols = [0, n, 0, w, o, e, 0, s, 0]
  const pending = new Uint8Array(90_000)
  let signals: number[] = []
  for (let cell = 0; cell < 9; cell++) {
    const z = symbols[cell]
    const a = 100 * (cell % 3) + 7 - 2 * z + 300 * (100 * Math.floor(cell / 3) + 52 + 2 * z)
    signals.push(4 * a + 3)
  }
  for (let tick = 0; tick <= 200; tick++) {
    const frame = new Uint8Array(10_000), incoming = new Uint8Array(10_000)
    frames.push(frame); inputs.push(incoming)
    const here: number[] = []
    history.push(here)
    const touched: number[] = []
    for (const q of signals) {
      const at = q >> 2, x = at % 300, y = (at / 300) | 0
      if (x >= 100 && x < 200 && y >= 100 && y < 200) {
        const local = x - 100 + 100 * (y - 100)
        frame[local] = q & 3
        here.push(local)
      }
      if (q & 1) {
        const dest = at + ((y & 1) ? (x ? -1 : 299) : (x === 299 ? -299 : 1))
        if (!pending[dest]) touched.push(dest)
        pending[dest] |= 1
      }
      if (q & 2) {
        const dest = at + ((x & 1) ? (y ? -300 : 89700) : (y === 299 ? -89700 : 300))
        if (!pending[dest]) touched.push(dest)
        pending[dest] |= 2
      }
    }
    signals = []
    for (const at of touched) {
      const x = at % 300, y = (at / 300) | 0, i = (x % 100) + 100 * (y % 100)
      const word = pending[at]
      if (x >= 100 && x < 200 && y >= 100 && y < 200) incoming[i] = word
      const out = lookup[kinds[i]][word]
      if (out) signals.push(4 * at + out)
      pending[at] = 0
    }
  }
  const store = 7 - result * 2 + 100 * (52 + result * 2)
  if (history[200].length !== 1 || frames[200][store] !== 3) throw Error('Block did not reset')
  return {kinds, frames, inputs, width: 100, last: 200, start: [...start], target, result, r, j, history}
}

export interface OperationRun extends Run {
  op: Operation
  origin: Site
  gates: Uint8Array
  old: number
  incoming: number
  expected: number
}
export function primitive(gate: number, i: number, j: number, pair: number) {
  const main = (i + j) & 1 ? 2 : 1
  return gate ? (pair === main ? 3 : 0) : pair & (3 ^ main)
}

function unpack(mask: string) {
  const v = BigInt('0x' + mask)
  return Uint8Array.from({length: 169}, (_, i) => Number((v >> BigInt(i)) & 1n))
}

// Literal 13×13 operation from CrossingData.lean. The only incoming bits
// arrive at tick 0. Every intermediate outgoing port must be silent.
export function operation(op: Operation, origin: Site, old: number, incoming: number): OperationRun {
  const ox = origin.x & 1, oy = origin.y & 1
  const [gates, h0, v0] = witnesses.operations[op][orientation(ox, oy)].map(unpack)
  const frames: Uint8Array[] = [], inputs: Uint8Array[] = []
  const pattern = (bits: number) => {
    const a = h0.map((h, p) => h + 2 * v0[p])
    if (bits & 1) a[78 + (oy ? 0 : 12)] ^= ox === oy ? 3 : 1
    if (bits & 2) a[6 + (ox ? 0 : 156)] ^= ox === oy ? 2 : 3
    return a
  }
  const expected = operationResult(op, ox, oy, incoming)
  let oldFrame = pattern(old)
  for (let t = 0; t <= 21; t++) {
    frames.push(oldFrame)
    const next = new Uint8Array(169), inp = new Uint8Array(169)
    inputs.push(inp)
    const ports = t === 0 ? old : t === 21 ? expected : 0
    for (let y = 0; y < 13; y++) {
      for (let x = 0; x < 13; x++) {
        const px = x + ((oy + y) & 1 ? 1 : -1), py = y + ((ox + x) & 1 ? 1 : -1)
        const index = x + y * 13
        const h = px >= 0 && px < 13 ? oldFrame[px + y * 13] & 1 : t === 0 && y === 6 ? incoming & 1 : 0
        const v = py >= 0 && py < 13 ? oldFrame[x + py * 13] & 2 : t === 0 && x === 6 ? incoming & 2 : 0
        inp[index] = h | v
        next[index] = primitive(gates[index], ox + x, oy + y, inp[index])
        if ((px === 1 && x === 0 || px === 11 && x === 12) && (oldFrame[index] & 1) !== (y === 6 ? ports & 1 : 0))
          throw Error('Horizontal boundary mismatch')
        if ((py === 1 && y === 0 || py === 11 && y === 12) && (oldFrame[index] & 2) !== (x === 6 ? ports & 2 : 0))
          throw Error('Vertical boundary mismatch')
      }
    }
    oldFrame = next
  }
  const wanted = pattern(expected)
  if (frames[21].some((a, p) => a !== wanted[p])) throw Error('Street tile reset mismatch')
  return {width: 13, last: 21, frames, inputs, op, origin, gates, old, incoming, expected}
}
