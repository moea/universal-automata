import type {Context,View} from '../scene'
import {icon} from '../icons'
import {Landscape, type Layout} from './landscape'
import {inspectNeighbours} from './neighbours'
import {Volume} from './history'
import {Bank} from './gpu'
import {cls,exchange,notation,pattern,seeds,metrics,evolve,bounded} from './engine'
import {proofs,proofNames,masks,counts,named,colors,pairs} from './catalogue'
import {toWolfram,fromWolfram,wolframBits} from '../numbering'
import './style.css'

export default function mount(ctx:Context):View {
 const {canvas,overlay,panel,tools,signal,clock}=ctx
 const $=<E extends HTMLElement=HTMLElement>(id:string)=>document.getElementById(id) as E
 const select=(id:string)=>$<HTMLSelectElement>(id)
 let initial=pattern(0),data=metrics(initial),rule=ctx.rule??461
 let preview=initial.slice(),buf=preview.slice(),saved=-1,revision=238
 const world=new Landscape(ctx.renderer,data)
 const bank=new Bank(ctx.renderer,initial)
 const volume=new Volume()
 let inVolume=false
 Object.assign(clock,{tick:18,max:192,hz:5,playing:true,unit:'Tick'})
 const arrangements:Layout[]=['Exchange','Activity','Families']
 tools.innerHTML=`<div class="at-layout">
 <div class="segments">
 <button id="matrix" title="64 × 64 Gray-code matrix">${icon('grid',15)}Matrix</button>
 <button id="history" title="Selected rule through time">${icon('layers',15)}Spacetime</button>
 <div class="at-more"><button id="other" aria-expanded="false" aria-controls="at-menu">Explore ${icon('down',14)}</button>
 <div class="at-pop" id="at-menu" hidden><div class="label">Arrange by</div>${arrangements.map((k,i)=>'<button data-view="'+k+'">'+icon((['exchange','wave','layers'] as const)[i])+' '+k+'</button>').join('')}<div class="label">Experiments</div>
 <button id="near-view">${icon('graph')}One bit away</button>
 <button id="transfer">${icon('layers')}296 worlds</button>
 <button id="probe">${icon('wave')}Eight probes</button></div></div>
 </div>
 <div class="at-subtools">
 <label>${icon('sliders',13)}<select id="filter" aria-label="Highlight rules">${named.map((s,i)=>'<option value="'+i+'">'+s+(i?' · '+counts[i].toLocaleString('en'):'')+'</option>').join('')}</select>${icon('down',13)}</label>
 <button id="flatten" class="bare" title="Toggle between overhead and raised views">${icon('box',14)}<span>3D</span></button></div>
 <div class="at-time" hidden>
  <select id="rendering" aria-label="Spacetime display">
    <option value="4">Departures from blank</option>
    <option value="1">Live cells</option>
    <option value="2">Changes since last tick</option>
  </select>
  <label class="row">Depth<input id="clip" type="range" aria-label="Visible depth" min="1" max="64" value="64"></label>
 </div></div>`
 overlay.innerHTML=`<div class="at-pin" id="pin"><span></span></div>
 <div id="at-hover" hidden></div>
 <div id="at-legend"></div>`
 panel.innerHTML=`
  <div class="row at-rule">
   <label class="at-number" title="Type a Wolfram rule number from 0 to 4095">
    <span>Rule</span><input id="rule" maxlength="4" inputmode="numeric" autocomplete="off" aria-label="Wolfram rule number">
   </label>
   <div class="row">
    <button class="icon bare" title="Previous rule" aria-label="Previous rule" id="prev-rule">${icon('left',18)}</button>
    <button class="icon bare" title="Next rule" aria-label="Next rule" id="next-rule">${icon('right',18)}</button>
    <button class="icon bare" id="random" aria-label="Random rule" title="Random rule">${icon('shuffle',15)}</button>
   </div>
  </div>
  <div class="at-monitor">
   <button id="open-preview" aria-label="Open Spacetime for the selected rule" title="See this rule through time"><canvas width="320" height="320" id="preview" aria-label="Live cells on a 64 by 64 periodic grid"></canvas></button>
   <button id="locate" class="icon" title="Locate on the map" aria-label="Locate selected rule">${icon('target')}</button>
   <span id="at-now"></span>
  </div>
  <div class="at-seed row"><label for="seed">Seed</label>
   <select id="seed">${seeds.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join('')}<option disabled value="-1">Custom</option></select>
   <button id="edit" class="icon bare" title="Draw your own seed" aria-label="Draw your own seed">${icon('cells',16)}</button>
  </div>
  <details class="panel-fold at-genes">
   <summary>Transitions <span id="notation"></span></summary>
   <div id="genes"></div>
   <div class="row at-between"><button id="swap" class="bare">${icon('exchange',14)}<span></span></button><button id="near" title="Compare all twelve one-bit changes">One bit away</button></div>
  </details>
  <div class="section at-proof" role="group" aria-label="Catalogue">
    <div id="facts"></div>
    <div id="bridges"></div>
  </div>`
 function hint(){
  if(inVolume)return ctx.hint('Drag to orbit   ·   Scroll to zoom   ·   Time runs upwards')
  ctx.hint(ctx.stage.clientWidth<=690?'Tap a rule · Drag to pan · Pinch to zoom':'Click to inspect   ·   Drag to pan   ·   Shift + drag to orbit   ·   Scroll to zoom')
 }
 const genes=$('genes')
 genes.innerHTML='<b></b>'+cls.map((c,i)=>'<span title="'+['None','One','Two adjacent','Two opposite','Three','Four'][i]+'">'+c+'</span>').join('')+
  ['Birth','Survive'].map((type,row)=>'<small>'+type+'</small>'+cls.map((c,i)=>'<button data-bit="'+wolframBits.indexOf(i+6*row)+'" aria-label="Toggle '+type.toLowerCase()+' '+c+'"></button>').join('')).join('')
 const thumb=$<HTMLCanvasElement>('preview').getContext('2d')!
 const number=$<HTMLInputElement>('rule')
 const tag=$('at-hover')
 function updateThumb(tick:number){
  if(tick===saved)return
  if(saved<0||tick<saved){preview=initial.slice();saved=0}
  for(;saved<tick;saved++){evolve(rule,preview,buf);const a=preview;preview=buf;buf=a}
  thumb.clearRect(0,0,320,320)
  thumb.fillStyle='#ffca8c'
  let pop=0
  for(let i=0;i<4096;i++)if(preview[i]){
   thumb.fillRect((i&63)*5,(i>>6)*5,4,4);pop++
  }
  $('at-now').textContent=pop.toLocaleString('en')+' live'
 }
 function setRule(n:number,locate=false){
  rule=n
  ctx.share(rule)
  const shown=toWolfram(rule)
  number.style.width=(String(shown).length+.45)+'ch'
  world.select(rule);saved=-1
  if(inVolume)volume.set(rule,initial)
  if(locate&&!inVolume&&world.zoom>1.6)world.locate(rule)
  number.value=String(shown)
  $('notation').textContent=notation(rule)
  const dual=exchange(rule)
  const swap=$<HTMLButtonElement>('swap')
  swap.lastElementChild!.textContent=dual===rule?'Self-exchange':'Exchange with '+toWolfram(dual)
  swap.disabled=dual===rule
  for(const b of genes.querySelectorAll('button')){
   const bit=Number(b.dataset.bit),k=wolframBits[bit],state=!!(shown>>bit&1)
   const changed=shown^(1<<bit)
   b.classList.toggle('on',state);b.setAttribute('aria-pressed',String(state))
   b.textContent=state?'1':'0'
   b.title=(k<6?'Birth':'Survival')+' · '+(['no neighbours','one neighbour','two adjacent','two opposite','three neighbours','four neighbours'][k%6])+' · '+(state?'−':'+')+(1<<bit)+' → Rule '+changed
   b.onclick=()=>setRule(fromWolfram(changed),true)
  }
  const p=proofs[rule]
  const fact=(s:string,c:string)=>'<div><i style="background:'+c+'"></i>'+s+'</div>'
  $('facts').innerHTML=fact(proofNames[p],colors[p])+
    (masks[rule][3]?fact('Finite start · origin test','#ffbd7a'):bounded(rule)?fact('Uniform starts confined','#afbac8'):'')+
    (masks[rule][4]?fact('Fixed patterned exterior','#7ec7c0'):'')
  $('bridges').innerHTML=(masks[rule][3]?'<button id="see-machine">Machine '+icon('external',13)+'</button>':'')+
   '<button id="see-universe">Universe '+icon('external',13)+'</button>'
  if($('see-machine'))$('see-machine').onclick=()=>ctx.navigate('machine',rule===453||rule===461?rule:dual)
  if($('see-universe'))$('see-universe').onclick=()=>ctx.navigate('intrinsic',rule)
  syncPin();if(inVolume)legend()
 }
 function syncPin(){
  const n=world.key(rule)
  const p=world.point(n)
  const pin=$('pin')
  const label='Rule '+toWolfram(n)+(n===rule?'':' ↔ '+toWolfram(rule))
  if(pin.firstElementChild!.textContent!==label)pin.firstElementChild!.textContent=label
  pin.hidden=inVolume||p.x<20||p.x>world.w-20||p.y<85||p.y>world.h-65||world.zoom>28
  pin.style.left=p.x+'px';pin.style.top=p.y+'px'
 }
 function changeSeed(next:Uint8Array){
  initial=next.slice();data=metrics(initial)
  bank.reset(initial);world.updateMetrics(data);if(inVolume)volume.set(rule,initial)
  saved=-1;clock.tick=0
 }
 function drawEditor(){
  const dialog=document.createElement('dialog')
  dialog.id='at-edit'
  dialog.innerHTML=`<div class="row at-between"><h2>Draw a seed</h2><button class="icon bare" aria-label="Close">${icon('close')}</button></div>
    <p>Paint or erase cells. Every rule will start with this same 64 × 64 grid.</p>
    <canvas width="512" height="512"></canvas><div class="row"><button>Clear</button><button>Invert</button><button class="primary">Apply to all rules</button></div>`
  document.body.append(dialog)
  const active=clock.playing;clock.playing=false
  const drawing=dialog.querySelector('canvas')!,g=drawing.getContext('2d')!,cells=initial.slice()
  const [close,clear,invert,apply]=dialog.querySelectorAll('button')
  function draw(){
   g.fillStyle='#090e14';g.fillRect(0,0,512,512)
   cells.forEach((v,i)=>{g.fillStyle=v?'#ffca87':'#17212c';g.fillRect(i%64*8,Math.floor(i/64)*8,7,7)})
  }
  let paint=0
  function brush(e:PointerEvent,start=false){
   const i=Math.floor(e.offsetX*64/drawing.clientWidth),j=Math.floor(e.offsetY*64/drawing.clientHeight)
   if(i<0||i>63||j<0||j>63)return
   if(start)paint=1-cells[j*64+i]
   cells[j*64+i]=paint;draw()
  }
  drawing.onpointerdown=e=>{drawing.setPointerCapture(e.pointerId);brush(e,true)}
  drawing.onpointermove=e=>{if(drawing.hasPointerCapture(e.pointerId))brush(e)}
  close.onclick=()=>dialog.close()
  clear.onclick=()=>{cells.fill(0);draw()}
  invert.onclick=()=>{cells.forEach((v,i)=>cells[i]=1-v);draw()}
  apply.onclick=()=>{select('seed').value='-1';changeSeed(cells);dialog.close()}
  dialog.onclose=()=>{clock.playing=active;dialog.remove()}
  signal.addEventListener('abort',()=>dialog.remove(),{once:true})
  dialog.showModal();draw()
 }
 function legend(){
  if(inVolume){
   $('at-legend').innerHTML='<div class="label">Spacetime · Rule '+toWolfram(rule)+'</div><div class="at-gradient"></div><div class="at-explain" id="at-interval"></div>'
   return
  }
  const f=world.filter,mode=world.layout
  const keys=mode==='Families'||f===1
  const classes=mode==='Exchange'
  const title=f?named[f]+' · '+(classes?pairsCount(f)+' classes':counts[f].toLocaleString('en')+' rules'):
    ({Matrix:'Boundary density',Exchange:'2,080 exchange classes',Families:'Construction families',Activity:'Increasing boundary density'})[mode]
  $('at-legend').innerHTML=`<div class="label">${title}</div>`+(keys&&f<=1?'<div class="at-key">'+(['A','F','G','Cook'] as const).map((k,i)=>'<span><i style="background:'+colors[k]+'"></i>'+['Intrinsic','Direct','Circuit','Cook*'][i]+'</span>').join('')+'</div>':
    f?'<div class="at-explain">Highlighted in amber</div>':'<div class="at-gradient"></div><div class="at-explain">'+(mode==='Activity'?'Centre → edge':'Low <span>High</span>')+'</div>')
 }
 function pairsCount(f:number){
  return pairs.filter(n=>masks[n][f]).length
 }
 function switchVolume(on:boolean){
  inVolume=on
  clock.renderedTick=undefined
  ctx.stage.classList.remove('at-close')
  if(on){
   volume.set(rule,initial)
   clock.replay()
   $('deck').textContent='64 × 64 cells · 64 layers of time'
   $('matrix').classList.remove('active');$('other').classList.remove('active')
   for(const b of more.querySelectorAll('[data-view]'))b.classList.remove('active')
   clearHover()
  }else world.dirty=true
  $('history').classList.toggle('active',on)
  $('locate').hidden=$('pin').hidden=on
  tools.querySelector<HTMLElement>('.at-subtools')!.hidden=on
  tools.querySelector<HTMLElement>('.at-time')!.hidden=!on
  legend();hint()
 }
 $('history').onclick=()=>switchVolume(true)
 $('open-preview').onclick=()=>switchVolume(true)
 select('rendering').onchange=()=>{volume.mask=+select('rendering').value;volume.dirty=true}
 $('clip').oninput=()=>{volume.cut=+$<HTMLInputElement>('clip').value;volume.dirty=true}
 function view(v:Layout){
  if(inVolume)switchVolume(false)
  $('matrix').classList.toggle('active',v==='Matrix')
  $('other').classList.toggle('active',v!=='Matrix')
  for(const b of more.querySelectorAll<HTMLButtonElement>('[data-view]'))b.classList.toggle('active',b.dataset.view===v)
  $('deck').textContent=({Matrix:'4,096 rules · 2,080 exchange classes',Families:'4,096 rules grouped by construction',Activity:'4,096 rules ordered by boundary density',Exchange:'2,080 classes under colour exchange'})[v]
  world.arrange(v,!matchMedia('(prefers-reduced-motion:reduce)').matches)
  if(world.zoom>3){world.flat=false;world.reset();world.arrange(v,false);showProjection()}
  legend()
 }
 const more=tools.querySelector<HTMLElement>('.at-pop')!
 function pop(on:boolean){more.hidden=!on;$('other').setAttribute('aria-expanded',String(on))}
 $('matrix').onclick=()=>view('Matrix')
 $('other').onclick=()=>pop(more.hidden)
 more.querySelectorAll<HTMLButtonElement>('button[data-view]').forEach(b=>b.onclick=()=>{view(b.dataset.view as Layout);pop(false)})
 window.addEventListener('pointerdown',e=>{if(!(e.target as Element).closest('.at-more'))pop(false)},{signal})
 window.addEventListener('keydown',e=>{if(e.key==='Escape')pop(false)},{signal})
 function showProjection(){
  $('flatten').innerHTML=world.flat?icon('grid',14)+'2D':icon('box',14)+'3D'
  $('flatten').setAttribute('aria-pressed',String(world.flat))
 }
 function reset(){
  if(inVolume){volume.reset();return}
  world.flat=false;world.reset();world.arrange(world.layout,false);showProjection()
 }
 function locate(){world.locate(rule,true);showProjection()}
 $('flatten').onclick=()=>{
  world.flat=!world.flat;showProjection()
  world.reset();world.arrange(world.layout,false)
 }
 select('filter').onchange=()=>{world.filter=+select('filter').value;world.paint();legend()}
 select('seed').onchange=()=>changeSeed(pattern(+select('seed').value,64,++revision))
 $('edit').onclick=drawEditor
 $('locate').onclick=locate
 $('random').onclick=()=>setRule(Math.floor(Math.random()*4096),true)
 $('prev-rule').onclick=()=>setRule(fromWolfram((toWolfram(rule)+4095)%4096),true)
 $('next-rule').onclick=()=>setRule(fromWolfram((toWolfram(rule)+1)%4096),true)
 number.onfocus=()=>number.select()
 number.oninput=()=>{number.value=number.value.replace(/[^0-9]/g,'')}
 number.onchange=()=>setRule(number.value?fromWolfram(Math.min(4095,+number.value)):rule,true)
 number.onkeydown=e=>{if(e.key==='Enter')number.blur();if(e.key==='Escape'){number.value=String(toWolfram(rule));number.blur()}}
 $('swap').onclick=()=>setRule(exchange(rule),true)
 $('near-view').onclick=$('near').onclick=()=>{pop(false);inspectNeighbours(rule,initial,clock,signal,n=>setRule(n,true))}
 $('probe').onclick=()=>ctx.navigate('detector')
 $('transfer').onclick=()=>ctx.navigate('transfer',proofs[rule]==='F'?rule:undefined)
 const refs=new Map<number,[number,number]>()
 let drag=false,spin=false,total=0
 const clearHover=()=>{tag.hidden=true;canvas.style.cursor='grab';if(world.hover!==-1){world.hover=-1;world.paint()}}
 canvas.addEventListener('wheel',e=>{
  e.preventDefault();clearHover();(inVolume?volume:world).magnify(Math.exp(-Math.min(240,Math.max(-240,e.deltaY))*.0019),e.offsetX,e.offsetY)
 },{passive:false,signal})
 canvas.addEventListener('dblclick',e=>{if(inVolume)return; const n=world.pick(e.offsetX,e.offsetY);if(n>=0){setRule(n);locate()}},{signal})
 canvas.addEventListener('contextmenu',e=>e.preventDefault(),{signal})
 canvas.addEventListener('pointerdown',e=>{
  clearHover();canvas.setPointerCapture(e.pointerId)
  refs.set(e.pointerId,[e.offsetX,e.offsetY]);drag=true;spin=e.shiftKey||e.button===2
  total=refs.size>1?50:0;canvas.style.cursor='grabbing'
 },{signal})
 canvas.addEventListener('pointermove',e=>{
  const x=e.offsetX,y=e.offsetY
  if(drag){
   const prev=refs.get(e.pointerId);if(!prev)return
   const dx=x-prev[0],dy=y-prev[1]
   total+=Math.hypot(dx,dy)
   if(refs.size>1){
    const other=Array.from(refs.entries()).find(([id])=>id!==e.pointerId)![1]
    const before=Math.hypot(prev[0]-other[0],prev[1]-other[1])
    if(before>5)(inVolume?volume:world).magnify(Math.hypot(x-other[0],y-other[1])/before,(x+other[0])/2,(y+other[1])/2)
    }else if(inVolume){
    if(spin){volume.dx+=dx;volume.dy+=dy}
    else{volume.yaw-=dx*.007;volume.tilt=Math.max(-1.52,Math.min(1.52,volume.tilt+dy*.007))}
    volume.dirty=true
   }else if(spin){world.angle+=dx*.006;world.pitch=Math.max(-1.45,Math.min(0,world.pitch+dy*.006))}
   else{world.dx+=dx;world.dy+=dy}
   world.dirty=true;refs.set(e.pointerId,[x,y]);return
  }
  if(inVolume)return
  const n=world.pick(x,y)
  if(n===-1||n===rule)return clearHover()
  if(world.hover!==n){world.hover=n;world.paint()}
  tag.hidden=false;canvas.style.cursor='pointer'
  tag.style.left=Math.min(x+15,world.w-186)+'px';tag.style.top=Math.max(4,y-42)+'px'
  tag.textContent='Rule '+toWolfram(n)+'  ·  '+notation(n)
 },{signal})
 function release(e:PointerEvent){
  refs.delete(e.pointerId);drag=refs.size>0;canvas.style.cursor='grab'
  if(!inVolume&&!drag&&total<5&&e.type==='pointerup'&&e.button===0){
   const n=world.pick(e.offsetX,e.offsetY)
   if(n!==-1){
    setRule(n)
    if(world.w<=900&&document.body.classList.contains('no-panel'))$('inspect').click()
   }
  }
 }
 canvas.addEventListener('pointerup',release,{signal})
 canvas.addEventListener('pointercancel',release,{signal})
 canvas.addEventListener('pointerleave',clearHover,{signal})
 view('Matrix');world.arrange('Matrix',false);setRule(rule)
 return {
  frame(dt){
   if(inVolume){
    updateThumb(clock.tick)
    volume.draw(ctx.renderer,clock.tick,world.cx,world.cy)
    const span=Math.max(0,clock.tick-63)+' <span>'+clock.tick+'</span>'
    const interval=$('at-interval')
    if(interval.innerHTML!==span)interval.innerHTML=span
    return
   }
   bank.seek(clock.tick)
   clock.renderedTick=bank.tick
   updateThumb(bank.tick)
   if(world.draw(dt,bank.texture,bank.tick)){
    syncPin()
    ctx.stage.classList.toggle('at-close',world.w<1300||world.zoom>1.25||Math.abs(world.dx)>70||Math.abs(world.dy)>70)
   }
  },
  resize(w,h,cx,cy){world.size(w,h,cx,cy);volume.dirty=true;hint()},
  dispose(){ctx.stage.classList.remove('at-close');world.dispose();bank.dispose();volume.dispose()},
  resetView:reset,
  zoom(f){(inVolume?volume:world).magnify(f)}
 }
}
