// Elementary Rule 54 §§3–4. All coordinates here count elementary cells and steps.
// The zero of local time is the grouped tick with the train halfway across
// the gap. The displayed interval lies entirely inside that free flight.
export const PITCH = 4 * 2 ** 24
export const GAP = PITCH / 2
export const END = 4 * 9996
export const FRONT = 'c7c3f77777ef'
export const TRAIN = '11d11ddd'.repeat(1249) + '11d11'
export const PHASES = 396
export const SUBSTEPS = 4
export const TARGET = '01001010'
export const mod = (x: number, n: number) => ((x % n) + n) % n

// The same interpreter table as lean/Rule54/phase.py. The source letter
// of code p is selected only in the first half of each 396-step cycle.
const interpreter = ('0R1 1R0 1R2 1R0 0L6 0L4 0L5 1L4 1R0 1L3 1L3 1L3 0L7 1L6 1L8 ' +
  '1L6 0R0 1L9 1L10 * 0R11 1R13 0R12 1R11 0L1 1R11 0L2 0R14 0R13 1R13').split(' ')

function production(p: number, short: boolean): number[] {
  if (p >= 151) return []
  if (p === 0) return [0, 0]
  const state = Math.floor((p - 1) / 10)
  const k = (p - 1) % 10
  const head = 1 + 10 * state
  if (k < 3) return [head + 7 + k, head + 4 + k]
  if (k === 3) return [head + 2, head + 2]
  const scan = Math.floor((k - 4) / 3)
  const letter = (k - 4) % 3
  const rule = interpreter[2 * state + scan]
  if (rule === '*') return letter === 0 ? [short ? 4 : 99] : []
  const next = 1 + 10 * Number(rule.slice(2))
  const right = rule[1] === 'R'
  if (letter === 1) return Array(right ? 4 : 1).fill(next + 1)
  if (letter === 2) return Array(right ? 1 : 4).fill(next + 2)
  const heads = Array(2 - scan).fill(next)
  const writes = Array(2 * Number(rule[0])).fill(next + (right ? 1 : 3))
  return right ? heads.concat(writes) : writes.concat(heads)
}

function emission(p: number, short: boolean): string {
  const letters = production(p, short)
  const n = 1 + 23 * (4 - letters.length)
  return letters.map(i => '0'.repeat(i) + '1' + '0'.repeat(197 - i)).join('') +
    '1'.repeat(Math.max(0, n - 47)).padStart(198, '0') +
    '1'.repeat(Math.min(n, 47)).padStart(198, '0')
}

// Skip an entire run of subtractors at a time. This recovers one marker
// station without enumerating the 56 million stations of the western bank.
function programWord(p: number, short: boolean, index: number): string {
  for (let batch = 0; batch < 2; ++batch) {
    const word = emission((p + batch) % PHASES, short)
    let d = 8, low = 1242
    for (let i = 0; i < word.length; ++i) {
      const high = word[i] === '1'
      const debit = low - (high ? 4 : 1)
      const count = Math.floor(debit / 3)
      if (index < count - 1) return FRONT
      if (index < count) return [FRONT, 'c71f870eee1', 'c71dc77ef'][debit % 3]
      index -= count
      if (index === 0) return high ? 'f8' + '7'.repeat(18) + 'e1' : 'c7ee1f877e1'
      const h = i === word.length - 1 ? 2 : 6
      if (index === 1) return high ? 'c' + '7'.repeat(2 * (h + d) - 9) + 'c7e1f70e1'
        : 'f' + '7'.repeat(2 * (h + d) - 2) + 'e1c7ef'
      index -= 2
      d += high ? 10 : 1
      low = 1241 - h - d
    }
  }
  throw new Error('Marker outside the two program batches')
}

export function makeProgram(short: boolean) {
  const index = short ? 2049 : 106009
  const bit = short ? 8 : 9
  const words = Array.from({length: PHASES}, (_, p) => programWord(p, short, index))
  const marker = -PITCH * index
  const offsets = [marker + bit, 0, 12, 43, GAP - 4, GAP, GAP + END - 7, GAP + END + 1]
  return {short, index, bit, words, marker, offsets, span: offsets[7] - offsets[0] + 1}
}
export type Program = ReturnType<typeof makeProgram>

// Evolve exactly three intermediate rows. At the next grouped tick the
// station repeats and the train has translated four cells towards the west.
export const rule54 = (l: number, m: number, r: number) => m ^ (l | r)
export function slices(hex: string) {
  const start = new Uint8Array(4 * hex.length + 16)
  for (let i = 0; i < start.length; i++) {
    const digit = hex[(i >> 2) - 2] ?? 'd'
    start[i] = (parseInt(digit, 16) >> (3 - (i & 3))) & 1
  }
  const rows = [start]
  for (let s = 1; s < 4; ++s) {
    const a = rows[s - 1]
    rows.push(a.map((m, j) => rule54(a[mod(j - 1, a.length)], m, a[(j + 1) % a.length])))
  }
  return (x: number, t: number) => {
    const i = x + 8
    return rows[mod(t, 4)][i >= 4 && i < start.length - 4 ? i : mod(i, 4)]
  }
}

export const ether = slices('')
export const front = slices(FRONT)
const groupedTrain = slices(TRAIN)
export const train = (x: number, t: number) => groupedTrain(x + 4 * Math.floor(t / 4), t)
export function trainBits(x: number, t: number): string {
  return [x - 4, x, x + END - 7, x + END + 1].map(i => train(i, t)).join('')
}
export function stationBits(x: number, t: number): string {
  return [x, x + 12, x + 43].map(i => front(i, t)).join('')
}

export const alignments = Array.from({length: 68}, (_, i) => {
  const z = i % 17 - 3, s = Math.floor(i / 17)
  const ends = trainBits(z, s)
  return {s, z, ends, pass: ends === TARGET.slice(4)}
})

export function flight(program: Program, phase: number) {
  const word = program.words[phase]
  const marker = slices(word)
  const views = [
    {name: 'Program', origin: program.marker, first: 0, last: 1, read: marker, center: 12},
    {name: 'Station', origin: 0, first: 1, last: 4, read: front, center: 22},
    {name: 'Leading end', origin: GAP, first: 4, last: 6, read: train, center: 0},
    {name: 'Trailing end', origin: GAP + END, first: 6, last: 8,
      read: (x: number, t: number) => train(x + END, t), center: 0},
  ]
  function bits(x: number, t: number) {
    return marker(program.bit + x, t).toString() + stationBits(x, t) + trainBits(x, t)
  }
  return {word, views, bits}
}
export type Flight = ReturnType<typeof flight>
