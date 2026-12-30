import {expect,test} from 'bun:test'
import {history} from './history'
import {mutations} from './neighbours'
import {evolve,pattern} from './engine'
import {toWolfram} from '../numbering'

test('live cells, changes and departures from the blank orbit are distinct channels',()=>{
 const seed=new Uint8Array(4096)
 seed[0]=1
 for(const rule of [461,453,0,4095,252]){
  const grid=history(rule,seed)
  let prior=new Uint8Array(4096),now=seed.slice(),blank=new Uint8Array(4096)
  for(let t=0;t<=192;t++){
   for(const p of [0,1,63,64,4095,2048]){
    const voxel=grid[t*4096+p]
    expect(voxel&1).toBe(now[p])
    expect((voxel>>1)&1).toBe(prior[p]^now[p])
    expect(voxel>>2).toBe(blank[p]^now[p])
   }
   const next=new Uint8Array(4096),nextBlank=new Uint8Array(4096)
   evolve(rule,now,next)
   evolve(rule,blank,nextBlank)
   prior=now;now=next;blank=nextBlank
  }
 }
})

test('each one-bit neighbour reports the exact changed cells at the requested tick',()=>{
 const seed=pattern(5)
 for(const tick of [0,2,19]){
  const sample=(n:number)=>{
   let a=seed.slice(),b=seed.slice()
   for(let t=0;t<tick;t++){evolve(n,a,b);[a,b]=[b,a]}
   return a
  }
  const x=sample(453),cases=mutations(453,seed,tick)
  expect(cases).toHaveLength(12)
  expect(cases.map(c=>c.slot)).toEqual(['B0','S0','B1','B2o','S1','S2o','B2a','B3','B4','S2a','S3','S4'])
  cases.forEach(({n,bits,difference},k)=>{
   expect(toWolfram(n)).toBe(595^(1<<k))
   const y=sample(n)
   expect(bits).toEqual(x.map((v,i)=>2*v+y[i]))
   expect(difference).toBe(x.reduce((sum,v,i)=>sum+(v^y[i]),0))
  })
 }
})
