import data from './witnesses.json'
import { orientation, primitive, ruleBit } from './model'
import { toWolfram } from '../numbering'

type Seam = [number[], Record<number, number[]>, Record<number, number[]>]
interface Layout {
  w: number
  g: number
  pictures: number[][][]
  seams: Seam[]
}
export const hosts = Object.keys(data.rules).map(Number).sort((a,b)=>toWolfram(a)-toWolfram(b))
export function layout(rule: number) {
  const i = (data.rules as Record<number, number>)[rule]
  return data.layouts[i] as unknown as Layout
}

export interface Film {
  rule: number
  width: number
  last: number
  gate: number
  ox: number
  oy: number
  old: number
  incoming: number
  expected: number
  // Positions inside the unpadded tile, relative to the background at time t.
  frames: Uint32Array[]
}

// Bits indexed by x%2 + 2*(y%2). A parity-dependent blank for rule 474.
export function background(rule: number, t: number) {
  if (rule === 252) return [1, 7, 8, 14][t % 4]
  return (rule === 453 || rule === 461) && (t & 1) ? 15 : 0
}
function localTable(rule: number) {
  const lut = new Uint8Array(4 * 4 * 32)
  for (let t = 0; t < 4; t++) {
    const current = background(rule, t), next = background(rule, t + 1)
    for (let p = 0; p < 4; p++) {
      const center = (current >> p) & 1
      const horizontal = (current >> (p ^ 1)) & 1, vertical = (current >> (p ^ 2)) & 1
      const mask = center | (horizontal * 6) | (vertical * 24)
      for (let k = 0; k < 32; k++) {
        const local = Array.from({length: 5}, (_, d) => ((mask ^ k) >> d) & 1)
        const delta = ((next >> p) & 1) ^ ruleBit(rule, local)
        if (!k && delta) throw Error('Background is inconsistent with the rule')
        lut[t * 128 + p * 32 + k] = delta
      }
    }
  }
  return lut
}

function picture([pass, gate, hm, vm]: number[][], kind: number, pair: number) {
  const on = new Set(kind ? gate : pass)
  for (const p of [...(pair & 1 ? hm : []), ...(pair & 2 ? vm : [])]) {
    if (!on.delete(p)) on.add(p)
  }
  return on
}

// The padded square in a certificate contains both lines of each seam.
// Split each sample into the prescribed interior and adjacent exterior.
function side(seam: Seam, bit: number, edge: number, width: number) {
  const stride = width + 2
  const vertical = edge < 2
  const pad = edge === 1 ? width : edge === 3 ? width * stride : 0
  function decode(cells: number[]) {
    const exterior: number[] = [], interior: number[] = []
    for (const p of cells) {
      const line = vertical ? p % stride : Math.floor(p / stride)
      ;(line === edge % 2 ? exterior : interior).push(p + pad)
    }
    return {exterior, interior}
  }
  const atRest = decode(seam[0])
  const signal = bit === 0 ? seam[1] : seam[2]
  return (t: number) => signal[t] ? decode(signal[t]) : atRest
}

function boundaries(rule: number, ox: number, oy: number, old: number, incoming: number) {
  const { seams, w } = layout(rule)
  const index = orientation(ox, oy)
  return [
    side(seams[index], (oy ? old : incoming) & 1, 0, w),
    side(seams[index ^ 1], (oy ? incoming : old) & 1, 1, w),
    side(seams[4 + index], (ox ? old : incoming) >> 1, 2, w),
    side(seams[4 + (index ^ 2)], (ox ? incoming : old) >> 1, 3, w),
  ]
}

// A physical tile includes one exterior line on each edge. At a boundary
// this MUST use the neighbour's recorded seam, never a wrap of this tile.
export function sampleCross(film: Film, x: number, y: number, tick: number) {
  const { rule, width: w, ox, oy, old, incoming, last, frames } = film
  if (x < 0 || x >= w || y < 0 || y >= w || tick < 0 || tick > last) throw Error('Invalid tile sample')
  const t = Math.min(tick, last - 1)
  const sides = boundaries(rule, ox, oy, old, incoming)
  const read = (i: number, j: number, step: number) => {
    const base = (background(rule,step) >> orientation(i,j)) & 1
    const d = i < 0 ? 0 : i === w ? 1 : j < 0 ? 2 : j === w ? 3 : -1
    const delta = d < 0 ? frames[step].includes(i + j*w)
      : sides[d](step).exterior.includes(i+1 + (j+1)*(w+2))
    return base ^ Number(delta)
  }
  const seed = [read(x,y,t),read(x-1,y,t),read(x+1,y,t),read(x,y-1,t),read(x,y+1,t)]
  const expected = read(x,y,t+1)
  if (ruleBit(rule,seed) !== expected) throw Error('Sample differs from the physical film')
  return { seed, t, expected }
}

// Replay exactly one primitive tile. Only sites in the closed cross of a
// difference can change relative to the evolving empty background. This also
// keeps the 640×640 four-phase case small without assuming hard-coded flights.
export function physical(rule: number, gate: number, ox: number, oy: number,
  old: number, incoming: number): Film {
  const {w, g, pictures} = layout(rule)
  const index = orientation(ox, oy)
  const expected = primitive(gate, ox, oy, incoming)
  const target = picture(pictures[index], gate, expected)
  const stride = w + 2, area = stride * stride
  const lut = localTable(rule)
  const sides = boundaries(rule, ox, oy, old, incoming)
  // Offset by one extra row in each direction for the halo of the halo.
  const flags = new Uint8Array(area + 2 * stride)
  const touched = new Int32Array(flags.length)
  const inside = new Uint8Array(area)
  for (let y = 1; y <= w; y++) {
    for (let x = 1; x <= w; x++) {
      inside[x + stride * y] = 1 + 32 * orientation(x - 1, y - 1)
    }
  }
  let count = 0
  function mark(p: number, b: number) {
    if (flags[p] === 0) touched[count++] = p
    flags[p] |= b
  }
  function emit(p: number) {
    mark(p, 1)
    mark(p + 1, 2); mark(p - 1, 4)
    mark(p + stride, 8); mark(p - stride, 16)
  }
  const frames: Uint32Array[] = []
  let live = Array.from(picture(pictures[index], gate, old))
  for (let t = 0; t <= g; t++) {
    const frame = new Uint32Array(live.length)
    const border = [0, 0, 0, 0]
    count = 0
    for (let i = 0; i < live.length; i++) {
      const p = live[i], x = p % stride, y = (p / stride) | 0
      frame[i] = x - 1 + w * (y - 1)
      if (x === 1) border[0]++
      if (x === w) border[1]++
      if (y === 1) border[2]++
      if (y === w) border[3]++
      emit(p + stride)
    }
    frames.push(frame)
    for (let d = 0; d < 4; d++) {
      const {exterior, interior} = sides[d](t)
      if (interior.length !== border[d] || interior.some(p => !(flags[p + stride] & 1))) {
        throw Error('Seam mismatch in rule ' + toWolfram(rule) + ' on edge ' + d + ' at step ' + t)
      }
      for (const p of exterior) emit(p + stride)
    }
    if (t === g) break
    live = []
    const phase = (t % 4) * 128
    for (let i = 0; i < count; i++) {
      const p = touched[i], within = inside[p - stride]
      if (within && lut[phase + within - 1 + flags[p]]) live.push(p - stride)
      flags[p] = 0
    }
  }
  if (live.length !== target.size || live.some(p => !target.has(p))) throw Error('Host reset mismatch')
  return {rule, width: w, last: g, old, incoming, expected, gate, ox, oy, frames}
}
