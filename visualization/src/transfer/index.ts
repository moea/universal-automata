import type {Context,View} from '../scene'
import {exchange,notation} from '../atlas/engine'
import {toWolfram,fromWolfram} from '../numbering'
import {catalogue,decode,encode,equal,groups,LIMIT,Orbit,PERIOD,step,type Bits,type Host} from './model'
import './style.css'

const tones = ['#83e4c6','#8eb8fb','#b6a3ed','#ffbe80','#f095ae']
const seed = (indices:number[]) => Uint8Array.from({length:PERIOD},(_,x)=>Number(indices.includes(x)))
const original = () => seed([3,7,8,9,12,17,20,21])
const context = (canvas:HTMLCanvasElement) => {
  const w=canvas.clientWidth,h=canvas.clientHeight
  // Bound the backing store even when the wall scrolls across nine screens.
  const d=Math.min(2,devicePixelRatio,Math.sqrt(6_000_000/(w*h)),16384/h)
  const width=Math.max(1,Math.round(w*d)), height=Math.max(1,Math.round(h*d))
  if(canvas.width!==width)canvas.width=width
  if(canvas.height!==height)canvas.height=height
  const c=canvas.getContext('2d')!
  c.setTransform(width/(w||1),0,0,height/(h||1),0,0)
  c.clearRect(0,0,w,h)
  return c
}
function label(host:Host) {
  return `Rule ${toWolfram(host.rule)}  ·  ${host.code.group}  ·  ${host.g} tick${host.g===1?'':'s'}`
}
const swatch = (group:string) => tones[groups.indexOf(group)]
const choices = groups.map((g,i)=>`<option value="${i+1}">${g}</option>`).join('')
const cell = (i:number) => `<button data-input="${i}" title="Toggle starting bit ${i}" aria-label="Starting bit ${i}"></button>`
type Tile = {i:number,x:number,y:number,w:number,h:number}

export default function mount(ctx:Context):View {
  const {clock,tools,overlay,panel,signal}=ctx
  Object.assign(clock,{tick:0,max:LIMIT,hz:3,playing:true,loop:true,unit:'Gen'})
  const standard = catalogue(false), dual = catalogue(true)
  let reversed = !!ctx.rule && !standard.some(c=>c.rule===ctx.rule) && dual.some(c=>c.rule===ctx.rule)
  let hosts = reversed ? dual : standard
  let chosen = hosts.findIndex(c=>c.rule === ctx.rule)
  if(chosen<0)chosen=hosts.findIndex(c=>c.representative===398)
  let start = original()
  let orbit = new Orbit(hosts,start)
  let decoded=false, half=false, zoom=1, old=-1, hover=-1
  let area:Tile[]=[]
  let visible=hosts.map((_,i)=>i)
  let words:Bits[]=[], exact:boolean[]=[]
  tools.innerHTML = `<div class="segments">
    <button data-decode="0" class="active">Host grids</button><button data-decode="1">Decoded</button>
  </div><select id="tf-filter" aria-label="Encoding family"><option value="0">All 296</option>${choices}</select>`
  overlay.innerHTML = `<div class="tf-scene">
    <div class="tf-head"><span class="label">Edit starting row</span>
    <div class="row"><button data-seed="1">Single</button><button data-seed="2">Shuffle</button><button data-seed="0">Reset</button></div></div>
    <div class="tf-edit">${Array.from({length:PERIOD},(_,i)=>cell(i)).join('')}</div>
    <div class="tf-live"><span>Rule 54</span><div></div><span>Decoded</span><div></div></div>
    <div class="tf-caption"><span class="tf-current"></span><span class="tf-count"></span></div>
    <div class="tf-wall"><canvas tabindex="0" aria-label="Living planar hosts. Select a tile to inspect its code, or use arrow keys to choose another host."></canvas><div class="tf-tip" hidden></div></div>
    <div class="tf-legend">${groups.map((g,i)=>`<button data-group="${i+1}" style="--tone:${tones[i]}">${g} <span>${hosts.filter(h=>h.code.group===g).length}</span></button>`).join('')}</div>
  </div>`
  panel.innerHTML = `<div class="tf-panel">
    <div class="section">
      <div class="row tf-nav"><button data-nav="-1" aria-label="Previous host">‹</button>
      <select aria-label="Select a direct Rule 54 host"></select><button data-nav="1" aria-label="Next host">›</button></div>
      <div class="tf-head"><span class="tf-family"></span><span class="tf-time"></span></div>
      <canvas class="tf-detail" aria-label="One host grid with highlighted decoder cells"></canvas>
      <div class="tf-head"><span class="label">Readout</span><span class="tf-score"></span></div>
      <div class="tf-compare"><span>Rule 54</span><div></div><span>Host</span><div></div></div>
      <p class="tf-how"></p>
      <button class="tf-half">See intermediate tick</button>
    </div>
    <div class="row tf-links">
      <button class="tf-dual" title="Exchange live and dead in all 296 hosts"></button>
      <button class="tf-atlas" title="Open this rule in Atlas">Atlas ↗</button>
    </div>
    <details class="panel-fold"><summary>How this rule encodes a bit</summary>
      <div class="value tf-rule"></div>
      <p class="tf-params"></p>
      <div class="tf-sample"></div>
    </details>
    <details class="panel-fold"><summary>How the rows are checked</summary>
      <p>The input repeats every 24 cells. Each host evolves its own periodic grid. One Rule 54 step takes one tick in 263 hosts and two ticks in the other 33.</p>
      <p>At each generation we check the full grid against the expected encoding and independently decode its row. Both must agree.</p>
      <p>With colour exchange, the 296 direct codes in §4 of the planar census cover 572 rule numbers. The 26 circuit and 13 intrinsic classes use separate constructions.</p>
    </details>
  </div>`
  const $ = <T extends HTMLElement=HTMLElement>(s:string)=>ctx.stage.querySelector<T>(s)!
  const root=$('.tf-scene')
  const wall=$<HTMLCanvasElement>('.tf-wall canvas')
  const detail=$<HTMLCanvasElement>('.tf-detail')
  const filter=$<HTMLSelectElement>('#tf-filter')
  const select=$<HTMLSelectElement>('.tf-nav select')
  const tip=$('.tf-tip')
  const editor=Array.from(root.querySelectorAll('button[data-input]'))
  const live=Array.from(root.querySelectorAll<HTMLDivElement>('.tf-live div'))
  live.forEach(s=>s.innerHTML='<i></i>'.repeat(PERIOD))
  const strips=Array.from(panel.querySelectorAll<HTMLDivElement>('.tf-compare div'))
  strips.forEach(s=>s.innerHTML='<i></i>'.repeat(PERIOD))
  const halfButton=$<HTMLButtonElement>('.tf-half')
  ctx.hint('Choose a grid to inspect it  ·  Switch to Decoded to compare all rows')

  function displayCode(host:Host,t:number) {
    const masks=host.code.phases[t%2][0]
    const left=orbit.source[t][PERIOD-1], right=orbit.source[t][1]
    const columns=(bit:number)=>masks.map(m=>((m>>(4*left+bit*2+right))&1)^host.flip).join('')
    const text=`First column at tick ${host.g*t}, top to bottom, with neighbours ${left} and ${right}.`
    const html=`<p>${text}</p><div>Bit 0 · ${columns(0)}<br>Bit 1 · ${columns(1)}</div>`
    const slot=$('.tf-sample')
    if(slot.innerHTML!==html)slot.innerHTML=html
  }

  function inspect(grid:Bits) {
    const host=hosts[chosen],t=clock.tick
    const color=swatch(host.code.group)
    displayCode(host,t)
    const intermediate=half&&host.g===2
    const state=intermediate?step(host,grid):grid
    const taps=host.reads[t%2]
    const c=context(detail)
    const w=detail.clientWidth, h=detail.clientHeight
    const dx=w/host.width, rows=Math.max(host.h,Math.ceil(7/host.h)*host.h), dy=h/rows
    const pad=Math.min(dx,dy)*.095
    for(let y=0;y<rows;y++) for(let x=0;x<host.width;x++){
      const bit=state[(y%host.h)*host.width+x]
      c.fillStyle=bit?color:'#172331'
      c.fillRect(x*dx+pad,y*dy+pad,dx-2*pad,dy-2*pad)
    }
    if(!intermediate) for(let i=0;i<PERIOD;i++){
      const tap=taps[i%taps.length]
      const x=i*host.g*dx,y=tap.y*dy
      c.strokeStyle='#fff6e3'
      c.lineWidth=1.1
      c.strokeRect(x+.5,y+.5,dx-1,dy-1)
      if(tap.invert){
        c.fillStyle=state[tap.y*host.width+i*host.g]?'#151820':'#fff6e3'
        c.fillRect(x+dx/2-1,y+dy/2-1,2,2)
      }
    }
    $('.tf-time').textContent=`Tick ${host.g*t+Number(intermediate)}`
    $('.tf-time').style.color=color
    const score=$('.tf-score')
    score.textContent=intermediate?'Between readings':exact[chosen]?'24 / 24 agree':'Difference'
    const inverted=taps.some(a=>a.invert)
    $('.tf-how').textContent=intermediate
      ? 'The code returns on the next tick.'
      : 'Read the outlined cells left to right.'+(inverted?' Invert each dotted cell.':' A live cell reads 1.')
    halfButton.hidden=host.g!==2
    halfButton.textContent=intermediate?'Return to readout':'See intermediate tick'
    halfButton.classList.toggle('active',intermediate)
    halfButton.setAttribute('aria-pressed',String(intermediate))
    for(let i=0;i<PERIOD;i++) {
      const a=orbit.source[t][i],b=words[chosen][i]
      const first=strips[0].children[i] as HTMLElement
      const second=strips[1].children[i] as HTMLElement
      first.style.background=a?'#f7efda':'#26323e'
      const sourceCell=live[0].children[i] as HTMLElement
      const hostCell=live[1].children[i] as HTMLElement
      sourceCell.classList.toggle('lit',!!a)
      hostCell.style.background=b?color:'#26323e'
      second.style.background=intermediate?'transparent':b?color:'#26323e'
    }
    strips[1].classList.toggle('paused',intermediate)
  }

  function draw() {
    wall.style.height=`${zoom*zoom*100}%`
    const c=context(wall)
    const w=wall.clientWidth,h=wall.clientHeight
    if(w<1||h<1)return
    const N=visible.length
    const cols=Math.max(1,Math.min(N,Math.round(Math.sqrt(N*w/(Math.max(1,h)*2.7)))))
    const rows=Math.ceil(N/cols)
    const dx=w/cols,dy=h/rows
    const gap=Math.min(3,dx*.13,dy*.18)
    const grids=orbit.at(clock.tick)
    area=[]
    c.imageSmoothingEnabled=false
    for(let j=0;j<N;j++){
      const i=visible[j], host=hosts[i]
      const x=(j%cols)*dx+gap*.5,y=Math.floor(j/cols)*dy+gap*.5
      const width=dx-gap,height=dy-gap
      const picked=i===chosen||i===hover
      area.push({i,x,y,w:width,h:height})
      c.fillStyle='#101c29'
      c.fillRect(x,y,width,height)
      c.fillStyle=exact[i]?(decoded?'#98f4d7':swatch(host.code.group)):'#ff9865'
      const nx=decoded?PERIOD:host.width,ny=decoded?1:host.h
      const data=decoded?words[i]:grids[i],sx=width/nx,sy=height/ny
      const pad=Math.max(0,Math.min(sx,sy)-1)*.075
      for(let v=0;v<ny;v++) for(let u=0;u<nx;u++) {
        if(data[v*nx+u]) c.fillRect(x+sx*u+pad,y+sy*v+pad,sx-2*pad,sy-2*pad)
      }
      if(picked){
        c.strokeStyle=i===chosen?'#fffdf5':'#d6eeff'
        c.lineWidth=i===chosen?1.55:1
        c.strokeRect(x-.4,y-.4,width+.8,height+.8)
      }
      if(width>95&&height>30){
        c.font='10px "IBM Plex Mono",monospace'
        c.fillStyle='#040913dd'
        c.fillRect(x,y,36,14)
        c.fillStyle='white'
        c.fillText(String(toWolfram(host.rule)),x+4,y+11)
      }
    }
  }

  function render() {
    const t=clock.tick
    if(t===old)return
    if(old!==-1)half=false
    old=t
    const grids=orbit.at(t)
    words=hosts.map((host,i)=>decode(host,grids[i],t))
    exact=hosts.map((host,i)=>equal(words[i],orbit.source[t]) && equal(grids[i],encode(host,orbit.source[t],t)))
    const count=visible.filter(i=>exact[i]).length
    $('.tf-count').textContent=`${count} / ${visible.length} agree`
    $('.tf-current').textContent=label(hosts[chosen])
    draw()
    inspect(grids[chosen])
  }

  function selectHost(i:number) {
    chosen=i
    const host=hosts[i]
    half=false
    ctx.share(host.rule)
    select.value=String(toWolfram(host.rule))
    $('.tf-family').textContent=host.code.group
    $('.tf-family').style.color=swatch(host.code.group)
    $('.tf-rule').textContent=notation(host.rule)
    $('.tf-params').textContent=`Each bit uses ${host.g===1?'one column':'two columns'}. The grid repeats every ${host.h} row${host.h===1?'':'s'}. One generation takes ${host.g===1?'one tick':'two ticks'}.`
    $('.tf-dual').textContent=`Exchange · Rule ${toWolfram(exchange(host.rule))}`
    old=-1;render()
    const tile=area.find(a=>a.i===chosen), view=wall.parentElement!
    if(tile && (tile.y<view.scrollTop || tile.y+tile.h>view.scrollTop+view.clientHeight))
      view.scrollTop=tile.y+(tile.h-view.clientHeight)/2
  }
  function filterHosts(){
    const index=Number(filter.value)-1
    visible=hosts.map((_,i)=>i).filter(i=>index<0||hosts[i].code.group===groups[index])
    select.innerHTML=visible.map(i=>toWolfram(hosts[i].rule)).map(n=>`<option value="${n}">Rule ${n}</option>`).join('')
    root.querySelectorAll<HTMLButtonElement>('[data-group]').forEach((b,i)=>
      b.classList.toggle('active',i===index))
    hover=-1;tip.hidden=true;wall.parentElement!.scrollTop=0
    selectHost(visible.includes(chosen)?chosen:visible[0])
  }
  function reset(resetTime=true) {
    editor.forEach((b,i)=>{
      b.textContent=String(start[i])
      b.setAttribute('aria-pressed',String(!!start[i]))
    })
    if(resetTime) clock.tick=0
    orbit=new Orbit(hosts,start)
    half=false;old=-1
    render()
  }
  function cycle(d:number){
    selectHost(visible[(visible.indexOf(chosen)+d+visible.length)%visible.length])
  }
  function hit(e:PointerEvent|MouseEvent) {
    const r=wall.getBoundingClientRect()
    const x=e.clientX-r.left,y=e.clientY-r.top
    return area.find(a=>x>=a.x-1&&x<a.x+a.w+1&&y>=a.y-1&&y<a.y+a.h+1)
  }

  wall.addEventListener('pointermove',e=>{
    const a=hit(e)
    if(hover===(a?.i??-1))return
    hover=a?.i??-1;tip.hidden=!a
    if(a) {
      tip.textContent=label(hosts[a.i])
      tip.style.left=Math.min(wall.clientWidth-tip.offsetWidth,a.x)+'px'
      tip.style.top=(a.y-wall.parentElement!.scrollTop>35?a.y-32:a.y+a.h+4)+'px'
    }
    draw()
  },{signal})
  wall.addEventListener('pointerleave',()=>{hover=-1;tip.hidden=true;draw()},{signal})
  wall.addEventListener('click',e=>{
    const i=hit(e)?.i
    if(i!==undefined)selectHost(i)
  },{signal})
  wall.addEventListener('keydown',e=>{
    const stepSize=area.filter(t=>t.y===area[0].y).length
    const delta=({ArrowDown:stepSize,ArrowUp:-stepSize,ArrowLeft:-1,ArrowRight:1} as Record<string,number>)[e.key]
    if(delta){e.preventDefault();cycle(delta)}
  },{signal})
  panel.addEventListener('click',e=>{
    const button=(e.target as HTMLElement).closest('button')
    if(!button)return
    if(button.dataset.nav)cycle(Number(button.dataset.nav))
    if(button.classList.contains('tf-half')){
      clock.playing=false;half=!half;inspect(orbit.at(clock.tick)[chosen])
    }
    if(button.classList.contains('tf-dual')){
      const n=hosts[chosen].representative
      reversed=!reversed;hosts=reversed?dual:standard
      chosen=hosts.findIndex(h=>h.representative===n)
      reset(false);filterHosts()
    }
    if(button.classList.contains('tf-atlas'))ctx.navigate('atlas',hosts[chosen].rule)
  },{signal})
  select.onchange=()=>{
    const rule=fromWolfram(Number(select.value))
    selectHost(hosts.findIndex(h=>h.rule===rule))
  }
  filter.onchange=()=>filterHosts()
  root.addEventListener('click',e=>{
    const data=(e.target as HTMLElement).closest('button')?.dataset
    if(!data)return
    if(data.group){
      filter.value=filter.value===data.group?'0':data.group
      filterHosts()
    }
    if(data.input){
      start[Number(data.input)]^=1
      clock.playing=false;reset()
    }
    if(data.seed){
      start=data.seed==='0'?original():data.seed==='1'?seed([12]):start.map(()=>Number(Math.random()<.38))
      reset()
    }
  },{signal})
  tools.addEventListener('click',e=>{
    const b=(e.target as HTMLElement).closest('button')
    if(!b)return
    decoded=b.dataset.decode==='1'
    tools.querySelectorAll('button').forEach(k=>k.classList.toggle('active',k===b))
    draw()
  },{signal})
  reset()
  filterHosts()
  function layout(w:number,h:number,cx:number){
    const left=tools.getBoundingClientRect().left-ctx.stage.getBoundingClientRect().left
    const top=tools.getBoundingClientRect().bottom-ctx.stage.getBoundingClientRect().top
    root.style.left=left+'px'
    root.style.top=(top+(h>670?15:6))+'px'
    root.style.width=Math.max(1,cx*2-left-(w<=900?16:26))+'px'
    root.style.bottom=(h<660?88:107)+'px'
    old=-1;render()
  }
  return {
    resize:layout,
    frame:render,
    zoom(k){
      zoom=Math.max(1,Math.min(3,zoom*k));tip.hidden=true;draw()
      const a=area.find(r=>r.i===chosen)
      if(a)wall.parentElement!.scrollTop=a.y+a.h*.5-wall.parentElement!.clientHeight/2
    },
    resetView(){filter.value='0';zoom=1;filterHosts()},
    dispose(){root.remove()},
  }
}
