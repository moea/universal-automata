import {expect,test} from 'bun:test'
import {toWolfram} from '../numbering'
import {simulate, lattice, example, physical, key, position, READ, COMMAND, evolve} from './model'

test('§4.3 single-diagonal rightward move and the changed last bit',()=>{
  const t=simulate(example,1)
  expect(t.sources[593]).toEqual([561,585])
  expect(t.echo[593]).toBe(0)
  expect(t.sources[1133]).toEqual([621])
  expect(t.writes[1139]).toBe(1)
  expect(t.output.join('')).toBe('111100110100')
  const changed=simulate([1,0,0,1,0],1)
  expect(changed.sources[1133]).toEqual([])
  expect(changed.writes[1139]).toBe(0)
  expect(changed.output.join('')).toBe('110100110100')
})

test('all interpreter and five-bit tape combinations agree with a direct tape step',()=>{
  for(let i=0;i<32;i++)for(let s=0;s<15;s++){
    const tape=Array.from({length:5},(_,p)=>i>>p&1)
    const t=simulate(tape,s)
    expect(t.echo[COMMAND]).toBe(1)
    expect(t.halt).toBe(s===9 && tape[2]===1)
    if(t.halt){expect(t.output.join('')).toBe('000000000000'); continue}
    const h=t.left?1:3
    expect(t.nextScan).toBe(tape[h])
    tape[2]=+(t.instruction[0]==='b')
    const output=[]
    for(let j=1;j<=4;j++)output.push(1,tape[h-j]||0,tape[h+j]||0)
    expect(t.output).toEqual(output)
    expect(t.samples[READ]).toBe(1)
  }
})

test('the exact Q-spaced memory row predicts every echo',()=>{
  const trace=simulate(example,1)
  const {positions,ends}=lattice(trace)
  for(let t=1;t<ends.length;t++){
    let right=0
    for(let i=ends[t-2]||0;i<ends[t-1];i++) if(positions[3*i]===1) right=1
    expect(right^trace.writes[t-1]).toBe(trace.echo[t])
  }
})

for(const rule of [453,461] as const){
  test('physical contacts in rule '+toWolfram(rule),()=>{
    const write=physical(rule,'write').frames
    expect(write[8]).toEqual(new Set([key(0,0),key(1,1)]))
    const pass=physical(rule,'pass').frames
    expect(pass[14]).toEqual(new Set([...pass[0]].map(k=>k+key(7,-7))))
    const absorb=physical(rule,'absorb').frames
    let bare=new Set([...absorb[0]].filter(k=>{const [x,y]=position(k);return x===y}))
    for(let t=0;t<8;t++)bare=evolve(rule,bare,!!(t%2))
    expect(absorb[8]).toEqual(bare)
  })
  test('terminal in rule '+toWolfram(rule),()=>{
    for(const mode of ['idle','arrival'] as const){
      const {frames,focus}=physical(rule,mode)
      expect(frames.map((frame,i)=>+frame.has(key(...focus!))^(i%2)).join('')).toBe(
        mode==='idle'?'00000000000':'00000000001')
      if(mode==='idle')expect(frames[0]).toEqual(frames[4])
    }
  })
}

import {trajectory} from './flight'
test('the camera traces exact right-branch positions through both stops',()=>{
  const from=621, to=1133
  for(let i=0;i<=1000;i++){
    const p=trajectory(from,to,i/1000)
    const age=p.slot-from
    expect(p.index).toBe(Math.min(age,to-p.slot))
    if(p.slot<to){
      const k=(age+p.index)/2
      expect(k & age).toBe(k)
    }
  }
  expect(trajectory(from,to,.5).index).toBe(256)
  expect(trajectory(from,to,1).weight).toBe(0)
})
