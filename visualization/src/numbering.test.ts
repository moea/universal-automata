import {expect,test} from 'bun:test'
import {fromWolfram, toWolfram, readRule, ruleQuery} from './numbering'
import {transition} from './atlas/engine'
import {ruleBit} from './intrinsic/model'
import {hosts} from './intrinsic/host'

test('all 4096 rule numbers and both generations of links round-trip',()=>{
  for(let n=0;n<4096;n++){
    expect(fromWolfram(toWolfram(n))).toBe(n)
    expect(toWolfram(fromWolfram(n))).toBe(n)
    const link=new URLSearchParams(ruleQuery(n,4095-n))
    expect(readRule(link)).toBe(n)
    expect(readRule(link,'host')).toBe(4095-n)
    expect(readRule(new URLSearchParams('rule='+n))).toBe(n)
  }
  expect(readRule(new URLSearchParams('wolfram=603&rule=453'))).toBe(461)
  for(const raw of ['', '4096', '-1', '1.2', '1e2', '12x']){
    for(const key of ['wolfram','rule']) expect(readRule(new URLSearchParams(key+'='+raw))).toBeUndefined()
  }
})

test('Wolfram’s descending table agrees with Atlas and Universe on all 4096 × 32 inputs',()=>{
  // Read west, north, centre, south, east in descending binary order.
  // The first occurrence of each symmetry class consumes the next high bit.
  const seen=new Set<string>()
  for(let cross=31;cross>=0;cross--){
    const [w,n,c,s,e]=cross.toString(2).padStart(5,'0').split('').map(Number)
    const count=w+n+s+e
    const shape=count===2 ? (w===e?'opposite':'adjacent') : String(count)
    const key=c+'-'+shape
    seen.add(key)
    const bit=11-[...seen].indexOf(key)
    for(let number=0;number<4096;number++){
      const id=fromWolfram(number), expected=(number>>bit)&1
      expect(transition(id,c,n,e,s,w)).toBe(expected)
      expect(ruleBit(id,[c,w,e,n,s])).toBe(expected)
    }
  }
  expect(seen.size).toBe(12)
})

test('paper examples retain their physical witnesses',()=>{
  expect([3824,3312,252,453,461,398,2254,1841].map(toWolfram))
    .toEqual([3506,3474,474,595,603,604,2142,1953])
  expect(hosts.map(toWolfram))
    .toEqual([474,595,603,3248,3250,3256,3258,3474,3482,3504,3506,3512,3514])
})
