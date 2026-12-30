import csv from '../../../lean/Rule54/aliases.csv?raw'
import {bounded,exchange} from './engine'
import {toWolfram} from '../numbering'
export type Proof = 'A'|'F'|'G'|'Cook'|''
export const proofNames = {A:'Intrinsic simulation',F:'Direct Rule 54 code',G:'Rule 54 circuit',Cook:'Conditional on Cook', '':'Unclassified'}
export const proofs=Array<Proof>(4096).fill('')
const starts=new Set<number>()
const bands=new Set([2708,2716,2740,2748,2772,2780,2804,2812,3164,931,3156,
 2709,2741,2773,2805,678,679,2726,1368,1369,3416,1557,1589,1621,
 2442,2474,2506,2717,2749,2781,2813,2254,1841,398,430,462,494,
 902,934,966,998,1205,1269])
const finite=new Set<number>()
for(const line of csv.trim().split(/\r?\n/).slice(1)){
 const [,host,dual,,,,,why,status]=line.split(',')
 for(const n of [+host,+dual]){
  proofs[n]=why as Proof
  if(status==='H')starts.add(n)
  if(why==='A'||why==='G'||bands.has(+host))finite.add(n)
 }
}
export const rules=Array.from({length:4096},(_,n)=>n)
// The exchange map always shows the smaller Wolfram number in each class.
// A proof may use either member as its physical witness.
export const pairKey=rules.map(n=>{
 const dual=exchange(n)
 return toWolfram(n)<=toWolfram(dual)?n:dual
})
export const pairs=rules.filter(n=>pairKey[n]===n).sort((a,b)=>toWolfram(a)-toWolfram(b))
export const named=['All rules','Halting test','Intrinsic','Finite starts','Fixed exterior','Confined','Self-exchange','Cook hypothesis','Unclassified']
export const masks=rules.map(n=>[true,['A','F','G'].includes(proofs[n]),proofs[n]==='A',starts.has(n),finite.has(n),
 bounded(n),n===exchange(n),proofs[n]==='Cook',!proofs[n]])
export const counts=named.map((_,i)=>masks.filter(m=>m[i]).length)
export const colors:{[K in Proof]:string}={'':'#7d96b9',A:'#c6a6ff',F:'#60dfd3',G:'#78afff',Cook:'#ff8c95'}
