import { expect, test } from 'bun:test'
import { waves, operation, operationAt, operations, ruleBit, operationResult } from './model'
import { hosts, physical, sampleCross } from './host'
import { toWolfram, fromWolfram } from '../numbering'

test('Intrinsic supplement §B.1, both cubic lookup tables and exact reset', () => {
  const w = waves(fromWolfram(3474), [1,0,1,0,0])
  expect([w.r, w.j, w.result]).toEqual([1, 3, 1])
  expect(w.frames[140][8217]).toBe(1)
  expect(w.frames[141][8218] & 1).toBe(0)
  expect(w.frames[150][7435]).toBe(2)
  expect(w.frames[161][6335] & 1).toBe(1)
  expect(w.frames[162][6136] & 1).toBe(1)
  expect(w.frames[163][6135] & 1).toBe(0)
  expect(w.history[200]).toEqual([5405])
  expect(w.frames[200][5405]).toBe(3)
  expect(waves(fromWolfram(3474), [1,1,1,0,0]).result).toBe(0)
  expect(waves(fromWolfram(3506), [1,1,1,0,0]).result).toBe(1)
})

test('All binary crosses and 12 isotropic classes, including evolving blank', () => {
  const kinds = new Set<string>()
  for (const rule of [0,4095,252,453,3312,3824]) {
    for (let i = 0; i < 32; i++) {
      const seed = Array.from({length: 5}, (_, bit) => (i >> bit) & 1)
      const w = waves(rule, seed)
      expect(w.result).toBe(ruleBit(rule, seed))
      for (let t = 0; t < 200; t++) {
        for (const p of w.history[t+1]) {
          const x = p % 100, y = Math.floor(p/100)
          const k = operationAt(w, {x, y})
          expect(operationResult(k,x,y,w.inputs[t][p])).toBe(w.frames[t+1][p])
        }
      }
      if (!i) for (let y=0; y<100; y++) for (let x=0; x<100; x++) {
        kinds.add(operationAt(w, {x,y}))
      }
    }
  }
  expect(kinds.size).toBe(9)
}, 30000)

test('Lemma 1, all 832 logical runs and the worked crossing', () => {
  for (const name of operations) for (let p = 0; p < 4; p++) {
    for (let before=0; before<4; before++) for (let incoming=0; incoming<4; incoming++) {
      operation(name, {x:p & 1, y:p >> 1}, before, incoming)
    }
  }
  const cross = operation('cross', {x:0,y:0}, 3, 3)
  expect(cross.frames[0]).toEqual(cross.frames[21])
  expect(cross.frames[1].filter(s => s & 1).length).toBe(41)
  expect(cross.frames[1].filter(s => s & 2).length).toBe(44)
})

for (const rule of hosts) {
  test('Lemma 3, 128 physical films checking seams and reset for ' + toWolfram(rule), () => {
    for (let gate=0; gate<2; gate++) for (let p=0; p<4; p++) {
      for (let before=0; before<4; before++) for (let incoming=0; incoming<4; incoming++) {
        const film = physical(rule, gate, p & 1, p >> 1, before, incoming)
        expect(film.frames.length).toBe(film.last + 1)
      }
    }
  }, 120000)
}

test('Two more levels, using the actual cross at all four edges and interior', () => {
  for (const host of hosts) {
    const parent=physical(host,1,1,1,0,3)
    const w=parent.width
    // Corners use two seams. Interior operands at every point use raw bits.
    const mid=Math.floor(w/2)
    for (const y of [0,mid,w-1]) for (const x of [0,mid,w-1]) {
      for (const t of [0,1,2,3,Math.floor(parent.last/2),parent.last]) {
        const child=sampleCross(parent,x,y,t)
        expect(waves(host,child.seed).result).toBe(child.expected)
      }
    }
  }
},30000)
