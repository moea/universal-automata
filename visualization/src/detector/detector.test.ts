import {expect, test} from 'bun:test'
import {END, FRONT, GAP, TARGET, alignments, flight, front, makeProgram, rule54, train} from './flight'
import {BAND_MAX, code, evolveBand, sourceIndependent} from './band'

test('All 396 phases agree with the station tables of §4 in both builds',()=>{
  for (const short of [false,true]) {
    const p = makeProgram(short)
    expect(p.offsets).toEqual([short ? -137506062328 : -7114143563767,
      0,12,43,33554428,33554432,33594409,33594417])
    expect(p.span).toBe(short ? 137539656746 : 7114177158185)
    expect(p.words.length).toBe(396)
    for (const [phase,word] of p.words.entries()) {
      const expected = phase === 98 ? (short ? 'c71f870eee1' : 'c71dc77ef')
        : !short && phase === 92 ? 'f8'+'7'.repeat(18)+'e1'
        : !short && phase === 41 ? 'c7ee1f877e1' : FRONT
      expect(word).toBe(expected)
      expect(flight(p,phase).bits(0,0)).toBe(phase === 98 ? TARGET : '11001010')
    }
  }
})

test('Physical spacetime windows follow Rule 54, including negative relative times',()=>{
  const p = makeProgram(false)
  for (const {read} of flight(p,98).views) {
    for (let t=-32;t<32;t++) for(let x=-58;x<=108;x++) {
      const actual = read(x,t+1)
      const expected = rule54(read(x-1,t),read(x,t),read(x+1,t))
      if (actual !== expected) throw Error(`Failed at (${x}, ${t})`)
    }
  }
  expect(front(0,0)).toBe(1)
  expect(train(END+1,0)).toBe(0)
  expect(p.offsets[5]).toBe(GAP)
})

test('Four train alignments survive. Only the central crossing matches all eight probes.',()=>{
  expect(alignments.length).toBe(68)
  expect(alignments.filter(a=>a.pass).map(a=>[a.s,a.z])).toEqual([[0,0],[1,7],[2,-2],[3,5]])
  for (const short of [false,true]) {
    const sample = flight(makeProgram(short),98)
    const matches = []
    for(let t=-32;t<=32;t++) for(let x=-3;x<=13;x++) {
      if (sample.bits(x,t) === TARGET) matches.push([x,t])
    }
    expect(matches).toEqual([[0,0]])
  }
})

test('Check both five-row codes from all eight Rule 54 input triples',()=>{
  for (const host of [2254,1841] as const) {
    expect([0,1,2,3,4].filter(c=>sourceIndependent(host,c))).toEqual([2,3])
    for(let n=0;n<8;n++) {
      const seed = new Set([-1,0,1].filter(x=>n & (1 << (1-x))))
      const {input,actual,expected} = evolveBand(host,seed,2)
      let row = seed
      for(let t=0;t<=BAND_MAX;t++) {
        for(const x of [-1,0,1]) for(let y=-6;y<=6;y++) {
          expect(input(x,y,t)).toBe(code(host,x,y,t,Number(row.has(x))))
          expect(actual(x,y,t)).toBe(expected(x,y,t))
        }
        const next = new Set<number>()
        for(let x=-t-2;x<=t+2;x++) {
          if (rule54(+row.has(x-1),+row.has(x),+row.has(x+1))) next.add(x)
        }
        row = next
      }
    }
  }
})

test('A cut through the data breaks agreement immediately for the central seed',()=>{
  const {actual,expected} = evolveBand(2254,new Set([0]),0)
  const differences = []
  for(let y=-9;y<=9;y++) for(let x=-8;x<=8;x++) {
    if (actual(x,y,1) !== expected(x,y,1)) differences.push([x,y,actual(x,y,1),expected(x,y,1)])
  }
  expect(differences).toEqual([[0,-4,1,0],[0,0,1,0]])
})
