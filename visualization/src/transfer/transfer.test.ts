import {test,expect} from 'bun:test'
import {toWolfram} from '../numbering'
import {catalogue, decode, encode, equal, groups, Orbit, PERIOD, step, elementary} from './model'

test('Five families cover all 296 direct classes and 572 numbered rules',()=>{
  const list=catalogue()
  expect(groups.map(g=>list.filter(h=>h.code.group===g).length)).toEqual([82,35,146,12,21])
  expect(new Set([...list,...catalogue(true)].map(h=>h.rule)).size).toBe(572)
  for(const hosts of [list,catalogue(true)]){
    const numbers=hosts.map(h=>toWolfram(h.rule))
    expect(numbers).toEqual([...new Set(numbers)].sort((a,b)=>a-b))
  }
})

test('Verify every local five-bit word in both phases at each column residue, including exchange',()=>{
  for(const flip of [false,true]) for(const host of catalogue(flip)) {
    for(let t=0;t<2;t++) for(let window=0;window<32;window++) {
      // A period-five word across 24 positions puts the five-bit window at
      // four distinct consecutive residues modulo four away from the join.
      const seed=Uint8Array.from({length:PERIOD},(_,i)=>(window>>(i%5))&1)
      const first=encode(host,seed,t)
      const next=step(host,first)
      const actual=host.g===1?next:step(host,next)
      const wanted=elementary(seed)
      if(!equal(decode(host,actual,t+1),wanted) || !equal(actual,encode(host,wanted,t+1))) {
        throw Error(`Rule ${toWolfram(host.rule)} phase ${t} word ${window}`)
      }
    }
  }
})

test('Replay all hosts forward, seek backward, and decode without consulting the source',()=>{
  const orbit = new Orbit(catalogue(),Uint8Array.from({length:PERIOD},(_,x)=>Number(x===5||x===18)))
  for (const t of [67,29,7,0]) orbit.at(t).forEach((a,i)=>{
    expect(equal(decode(orbit.hosts[i],a,t),orbit.source[t])).toBe(true)
  })
})
