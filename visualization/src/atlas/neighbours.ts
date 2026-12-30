import {cls,pack,wordStep} from './engine'
import {icon} from '../icons'
import {toWolfram,wolframBits} from '../numbering'
import type {Clock} from '../scene'

/** Compare exact finite tori at one clock time. A match is only local evidence. */
export function mutations(rule:number,seed:Uint8Array,tick:number) {
 const first=pack(seed)
 function sample(n:number) {
  let a=first.slice(), b=new Uint32Array(128)
  for(let k=0;k<tick;k++){wordStep(n,a,b);[a,b]=[b,a]}
  return a
 }
 const base=sample(rule)
 return wolframBits.map(k=>{
  const n=rule^(1<<k),other=sample(n),bits=new Uint8Array(4096)
  let difference=0
  for(let i=0;i<bits.length;i++){
   const x=base[i>>>5]>>>(i&31)&1,y=other[i>>>5]>>>(i&31)&1
   bits[i]=x*2+y;difference+=x^y
  }
  return {n,bits,difference,slot:(k<6?'B':'S')+cls[k%6]}
 })
}

export function inspectNeighbours(rule:number,seed:Uint8Array,clock:Clock,signal:AbortSignal,select:(n:number)=>void){
 const wasPlaying=clock.playing
 clock.playing=false
 const el=document.createElement('dialog')
 el.className='at-mutations'
 el.innerHTML=`<div class="row at-between"><span class="label">Comparison · Tick ${clock.tick}</span>
 <button class="icon bare" aria-label="Close" autofocus>${icon('close')}</button></div>
 <h2></h2><p>Change one transition. <em>Mint</em> cells appear, <strong>amber</strong> cells disappear.
 Select a rule to continue from it.</p><div class="at-near"></div>`
 const list=el.querySelector<HTMLElement>('.at-near')!
 function refresh(){
  el.querySelector('h2')!.textContent='One bit from Rule '+toWolfram(rule)
  list.replaceChildren()
  for(const {n,bits,difference,slot} of mutations(rule,seed,clock.tick)){
   const button=document.createElement('button')
   button.innerHTML=`<div class="row at-between"><b>${toWolfram(n)}</b><span>${slot}</span></div>
    <canvas width="192" height="192"></canvas><small>${difference===0?'Same at tick '+clock.tick:difference.toLocaleString('en')+' changed'}</small>`
   const g=button.querySelector('canvas')!.getContext('2d')!
   for(let j=0;j<bits.length;j++){
    if(!bits[j])continue
    g.fillStyle=['','#66f6d0','#ffc484','#526b87'][bits[j]]
    g.fillRect((j&63)*3,(j>>6)*3,2.6,2.6)
   }
   button.onclick=()=>{rule=n;select(n);refresh()}
   list.append(button)
  }
 }
 document.body.append(el);refresh();el.showModal()
 el.querySelector('button')!.onclick=()=>el.close()
 el.onclose=()=>{if(!signal.aborted)clock.playing=wasPlaying;el.remove()}
 signal.addEventListener('abort',()=>el.remove(),{once:true})
}
