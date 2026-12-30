import * as THREE from 'three'
import type { Context, View } from '../scene'
import { icon } from '../icons'
import { toWolfram, fromWolfram } from '../numbering'
import { LAST, READ, COMMAND, example, simulate, type Host, type Experiment } from './model'
import { Camera, coord, Display, Grid, empty } from './view'
import {flightDuration, stops, trajectory} from './flight'
import './machine.css'

const experiments: Record<Experiment,[string,string]> = {
  write: ['Write a mark','Two seven-cell packets collide. At tick 8 only the adjacent sites (0, 0) and (1, 1) remain.'],
  absorb: ['Read one','The returning diagonal absorbs the probe. At tick 8 the line matches its evolution without a probe.'],
  pass: ['Read zero','The probe crosses the empty line. Its seven cells reappear at tick 14, displaced by (+7, −7).'],
  arrival: ['Halt signal','The incoming packet strikes the 13-site terminal. The watched site first lights at tick 10.'],
  idle: ['Idle terminal','Without a packet the terminal repeats after four ticks. The watched site stays dark even as the exterior flashes.'],
}
const labelNames=['clock','source','target','left','right','cell','axis'] as const
type Label=typeof labelNames[number]
const reduced=()=>window.matchMedia('(prefers-reduced-motion: reduce)').matches
const fieldNames = ['Validity 1','Left 1','Right 1','Validity 2','Left 2','Right 2']
const fieldSlots=fieldNames.map((_,i)=>READ+12*i)
const variable=[-1,1,3,-1,0,4]
const tickSlots=[0,512,561,593,621,COMMAND,...fieldSlots,1145,1181,1217,1247,LAST]

export default function mount(ctx:Context):View {
  const {renderer,panel,overlay,clock,tools,signal}=ctx
  const scene=new THREE.Scene()
  const cam=new Camera(ctx)
  let mode:Experiment='write', host:Host=ctx.rule===461?461:453
  ctx.share(host)
  let state=1, bits:number[]=[...example], trace=simulate(bits,state)
  let graph=new Display(trace), grid=new Grid(host,mode), local=false
  let selected=-1, solo=false, slot=1133, phase=.3
  let shot: {from:number, to:number, base:ReturnType<Camera['pose']>, start:number, step:number}|undefined
  const defaultHint='Select a row to inspect · Drag to orbit · Scroll to zoom'
  let lastTick=-1,revision=-1
  const shadow=document.createElement('div')
  shadow.className='mc-shadow'
  overlay.append(shadow)
  const annotations=new Map<Label,HTMLElement>()
  for(const name of labelNames) {
    const el=document.createElement('div')
    el.className='mc-tag mc-tag-'+name
    annotations.set(name,el)
    overlay.append(el)
  }
  const $=<T extends HTMLElement=HTMLElement>(q:string)=>panel.querySelector<T>(q)!
  const all=(q:string)=>panel.querySelectorAll<HTMLButtonElement>(q)
  function mark(el:HTMLElement, active:boolean) {
    el.classList.toggle('active',active)
    el.setAttribute('aria-pressed',String(active))
  }
  function annotate(name:Label,p:THREE.Vector3,text:string,dx=0,dy=0) {
    const el=annotations.get(name)!
    const pt=cam.screen(p), x=pt.x+dx, y=pt.y+dy
    const narrow=cam.width<690
    const obscured=y<145 && x<Math.min(350,cam.width-32)
    if(!text || x<5 || x>2*cam.cx-5 || y<5 || y>cam.height-86 || obscured ||
      (narrow && (name==='left'||name==='right'||name==='axis'))) {
      el.hidden=true
      return
    }
    el.hidden=false
    if(el.textContent!==text) el.textContent=text
    el.style.left=x+'px'; el.style.top=y+'px'
  }
  function setSlot(t:number){
    clock.tick=Math.max(0,Math.min(clock.max,t))
    selected=-1; lastTick=-1
    clock.playing=false
  }
  function renderTrace(){
    const t=clock.tick
    const ancestor=trace.sources[t]
    if(!ancestor.includes(selected)) selected=ancestor[0] ?? -1
    const event=trace.writes[t]?'Write':trace.probes[t]?'Probe':'No probe'
    const field=fieldSlots.indexOf(t)
    const focus=field>=0 && !trace.halt?fieldNames[field]:t===COMMAND?'Instruction':t===1145 && !trace.halt?'End of word':t===0?'Clock mark':''
    $('#mc-detail').textContent=focus || event
    $('#mc-now').textContent=String(t)
    $('#mc-echo').textContent=String(trace.echo[t])
    $('#mc-reply').textContent=trace.probes[t]?String(trace.replies[t]):'–'
    $('#mc-write').textContent=String(trace.writes[t])
    const len=ancestor.length
    $('#mc-why').textContent = len>1?
      (len%2===0?'The echoes cancel in pairs.':'One echo survives cancellation.'):
      len===1?`Mark ${selected} returns after ${t-selected} ${t-selected===1?'slot':'slots'}.`:
      t===0?'The first mark starts the clock.':trace.writes[t]?'The line is clear for a new mark.':'No earlier mark returns.'
    const list=$('#mc-sources')
    // Reserve a single line for all returns, even on slots without an echo.
    // Reuse the controls when selecting another source in the same slot.
    const key=len?t+'/'+ancestor.join(','):''
    if(list.dataset.returns!==key){
      list.dataset.returns=key
      list.innerHTML=ancestor.map(q=>`<button type="button" data-source="${q}" aria-label="Highlight the return from slot ${q}" title="${q} + 2^${Math.log2(t-q)} = ${t}">${q}</button>`).join('')
    }
    all('[data-source]').forEach(b=>mark(b,Number(b.dataset.source)===selected))
    all('[data-mark]').forEach(b=>mark(b,Number(b.dataset.mark)===t))
    all('[data-field]').forEach(b=>mark(b,Number(b.dataset.field)===field))
    const isolate=$<HTMLButtonElement>('#mc-isolate')
    isolate.disabled=selected<0 && !solo
    mark(isolate,solo)
    const probe=t===COMMAND&&trace.halt?'arrival':trace.probes[t]?(trace.echo[t]?'absorb':'pass'):'write'
    const localBtn=$<HTMLButtonElement>('#mc-local')
    localBtn.dataset.experiment=probe
    localBtn.title=experiments[probe][0]
    const src=$<HTMLButtonElement>('#mc-origin')
    src.disabled=selected<0
    src.title=selected<0?'No returning mark':'Go to write '+selected
  }

  function currentTape(){
    const stop=trace.halt
    all('[data-bit]').forEach(b=>{
      const i=Number(b.dataset.bit)
      b.textContent=String(bits[i])
      mark(b,!!bits[i])
    })
    $<HTMLSelectElement>('#mc-state').value=String(state)
    $('#mc-instruction').textContent=stop?'Halt at slot 1024':
      `Write ${trace.instruction[0]==='b'?1:0} · move ${trace.left?'left':'right'} · state ${trace.instruction.slice(2)}`
    all('[data-field]').forEach(b=>{
      const i=Number(b.dataset.field)
      b.textContent=String(trace.echo[fieldSlots[i]])
      b.title=fieldNames[i]+', slot '+fieldSlots[i]
      b.disabled=stop
    })
    $('#mc-out').textContent=stop?'No next word':[0,3,6,9].map(i=>trace.output.slice(i,i+3).join('')).join('  ')
    const op=$('#mc-test')
    op.textContent=stop?'Inspect the detector at the halt pulse.':'Toggle +2 and compare the final read at slot 1133.'
    const cancel=$<HTMLButtonElement>('[data-mark="593"]')
    cancel.textContent=trace.sources[593].length>1?'Cancellation':'Slot 593'
    renderTrace()
  }
  function prepare(){
    lastTick=-1
    trace=simulate(bits,state)
    scene.remove(graph.group)
    empty(graph.group)
    graph=new Display(trace)
    if(!local) scene.add(graph.group)
    selected=-1
    currentTape()
  }

  function controls(){
    tools.innerHTML=`<div class="segments mc-modes">
      <button data-mode="serial">${icon('wave',15)} Echoes</button>
      <button data-mode="physical">${icon('grid',15)} Local ticks</button>
    </div>
    <button id="mc-follow">${icon('orbit',15)}<span>Follow echo</span></button>`
    panel.innerHTML=`<div class="mc-read">
    <div class="section">
      <div class="row mc-between"><span class="label">Input tape</span>
        <select id="mc-state" aria-label="Initial interpreter state">${Array.from({length:15},(_,i)=>`<option value="${i}">State ${i}</option>`).join('')}</select>
      </div>
      <div class="mc-tape">${['−2','−1','Head','+1','+2'].map((s,i)=>`<div><span class="label">${s}</span><button data-bit="${i}" aria-label="Flip bit at ${s}"></button></div>`).join('')}</div>
      <div id="mc-instruction"></div>
      <div class="row mc-examples"><span class="muted">Examples</span><button class="bare" data-preset="right">Right move</button><button class="bare" data-preset="halt">Halt</button></div>
    </div>
    <div class="section">
      <div class="row mc-between"><span class="label">Slot <b id="mc-now"></b></span><span class="value" id="mc-detail"></span></div>
      <div class="mc-stats">${['echo','reply','write'].map(label=>`<div><span class="label">${label}</span><div class="value" id="mc-${label}"></div></div>`).join('')}</div>
      <p class="muted" id="mc-why"></p>
      <div class="mc-return"><div id="mc-sources" role="group" aria-label="Returning writes"></div><button id="mc-origin" class="icon" aria-label="Go to write">${icon('back',14)}</button>
        <button id="mc-isolate" title="Dim marks outside the selected contribution">Isolate</button></div>
      <div class="row mc-presets"><button data-mark="593">Cancellation</button><button data-mark="1024">Clock</button><button data-mark="1133">Read</button></div>
      <button id="mc-local" class="primary">${icon('microscope',16)} Inspect local ticks</button>
    </div>
    <details class="panel-fold"><summary>Tape read and output</summary>
      <div class="muted">Each triple reads validity, left, right.</div>
      <div class="mc-fields">${fieldNames.map((name,i)=>`<button data-field="${i}" aria-label="Inspect ${name} at slot ${fieldSlots[i]}"></button>`).join('')}</div>
      <div class="row mc-between"><span class="label">Next</span><span class="value" id="mc-out"></span></div>
      <p class="muted" id="mc-test"></p>
    </details>
    <details class="panel-fold"><summary>Reading the diagram</summary>
        <p class="muted">One sweep of the 15-state interpreter. Each row advances 2<sup>177</sup> ticks. One unit Q spans 2<sup>176</sup> diagonal positions.</p>
        <p class="muted">Time runs down the plot. Each point is one stored mark at a slot boundary. The clock starts at slot zero. Later writes share its diagonal.</p>
        <p class="muted">A write echoes at delays of 1, 2, 4, 8… slots. Coincident returns cancel in pairs. Select a slot number to highlight the returning write. The raised diamond connects each write to the read just before its return slot. Height is illustrative. Follow echo traces the right branch with the clock paused at the selected slot. Between returns it chooses the nearest echo with a split.</p>
        <p class="muted">A probe passes for zero and disappears for one. The controller reads triples in validity, left, right order. The corresponding field in the next word follows 42 slots later.</p>
    </details>
    </div>
    <div class="mc-physical" hidden>
      <div class="section">
        <div class="row mc-between"><span class="label">Physical rule</span><span class="value" id="mc-rule"></span></div>
        <div class="segments">${[453,461].map(toWolfram).map(n=>`<button data-host="${n}">${n}</button>`).join('')}</div>
        <label class="row mc-between mc-choice"><span class="label">Experiment</span>
          <select id="mc-experiment">${Object.entries(experiments).map(([m,[title]])=>`<option value="${m}">${title}</option>`).join('')}</select>
        </label>
        <p class="muted" id="mc-desc"></p>
        <div class="row mc-presets"><button id="mc-replay">${icon('play',13)} Replay</button><button id="mc-end">Last tick</button></div>
      </div>
      <div class="section">
        <div class="row mc-between"><span class="label">Selected site</span><span class="value" id="mc-site"></span></div>
        <div class="row mc-between"><span class="label">Site state</span><span class="value" id="mc-statebit"></span></div>
        <div class="row mc-between"><span class="label">Exterior</span><span class="value" id="mc-background"></span></div>
        <button id="mc-back">${icon('back',14)} Back to slot <span id="mc-previous"></span></button>
      </div>
      <details class="panel-fold"><summary>Reading the tiles</summary>
        <p class="muted">Raised cells differ from the alternating exterior. Amber means live and blue means dead. The ring marks the detector site when present.</p>
        <p class="muted">This is an isolated local calculation. Coordinates are relative to the device.</p>
      </details>
    </div>`
  }

  function setupPhysical(){
    scene.remove(grid.group)
    empty(grid.group)
    grid=new Grid(host,mode)
    if(local) scene.add(grid.group)
    all('[data-host]').forEach(button=>mark(button,Number(button.dataset.host)===toWolfram(host)))
    $<HTMLSelectElement>('#mc-experiment').value=mode
    $('#mc-rule').textContent=host===453?'B02a / S012a':'B02a2o / S012a'
    $('#mc-desc').textContent=experiments[mode][1]
    $('#mc-previous').textContent=String(slot)
    cam.reset(true,grid.span)
    Object.assign(clock,{max:grid.movie.max,hz:2.6,playing:false,tick:0,loop:false,unit:'Tick'})
    lastTick=-1
  }

  function stopShot(){
    if(!shot)return
    shot=undefined
    phase=.3
    follow.querySelector('span')!.textContent='Follow echo'
    mark(follow,false)
    ctx.hint(defaultHint)
    lastTick=-1
  }

  function takeShot(){
    if(shot) {
      if(shot.step<0) stopShot()
      else {
        shot.step++
        lastTick=-1
        frame(0)
      }
      return
    }
    clock.playing=false
    // Playback can be stopped between echoes. Pick the nearest actual
    // return with a dyadic distance of at least two for a visible split.
    if(selected<0 || clock.tick-selected<2 || !trace.sources[clock.tick].includes(selected)) {
      const events=trace.sources.map((v,q)=>({q,s:v[0]})).filter(e=>e.q-e.s>=2)
      const best=events.reduce((a,b)=>Math.abs(a.q-clock.tick)<=Math.abs(b.q-clock.tick)?a:b)
      setSlot(best.q)
      selected=best.s
      renderTrace()
    }
    shot={from:selected,to:clock.tick,base:cam.pose(),start:performance.now(),step:reduced()?0:-1}
    mark(follow,true)
    follow.querySelector('span')!.textContent=shot.step<0?'Stop shot':'Next point'
    if(shot.step>=0) {
      lastTick=-1
      frame(0)
    }
  }

  function track(){
    if(!shot)return
    if(local || clock.playing || clock.tick!==shot.to || selected!==shot.from || (shot.step<0 && reduced())){
      stopShot()
      return
    }
    const u=shot.step<0?Math.min(1,(performance.now()-shot.start)/flightDuration):stops[Math.min(3,shot.step)]
    const p=trajectory(shot.from,shot.to,u)
    cam.follow(shot.base,p)
    if(u>=1){
      stopShot()
      return
    }
    phase=p.phase
    const label=p.slot===shot.from?'Write':p.slot===shot.to?'Return':'Path'
    const msg=`${label} ${p.slot} · +${p.index} Q · ${shot.step<0?'Drag to stop':'Step through the path'}`
    ctx.hint(msg)
    if(shot.step===2)follow.querySelector('span')!.textContent='End shot'
    return p
  }

  function switchTo(isLocal:boolean){
    stopShot()
    follow.hidden=isLocal
    if(!local) slot=clock.tick
    local=isLocal
    for(const tag of annotations.values()) tag.hidden=true
    tools.querySelectorAll<HTMLElement>('[data-mode]').forEach(button=>mark(button,(button.dataset.mode==='physical')===local))
    $('.mc-read').hidden=local; $('.mc-physical').hidden=!local
    scene.remove(graph.group,grid.group)
    if(local) {
      setupPhysical()
      ctx.hint('Select a tile to inspect it · Drag to orbit · Scroll to zoom')
    } else {
      Object.assign(clock,{tick:slot,max:LAST,hz:44,playing:false,loop:true,unit:'Slot'})
      cam.reset(false,[3000,2240])
      scene.add(graph.group)
      ctx.hint(defaultHint)
      currentTape()
    }
    panel.parentElement?.scrollTo(0,0)
    lastTick=-1
  }

  controls()
  const follow=tools.querySelector<HTMLButtonElement>('#mc-follow')!
  // User input always wins, including wheel and pinch gestures before the
  // camera receives them. Releasing a drag never resumes a shot.
  for(const type of ['wheel','pointerdown'])ctx.canvas.addEventListener(type,stopShot,{signal,capture:true})
  panel.addEventListener('pointerdown',stopShot,{signal,capture:true})
  panel.addEventListener('change',stopShot,{signal,capture:true})
  document.addEventListener('keydown',ev=>{if(ev.key==='Escape')stopShot()},{signal})
  window.addEventListener('blur',stopShot,{signal})
  Object.assign(clock,{tick:slot})
  switchTo(false)
  tools.addEventListener('click',ev=>{
    const b=(ev.target as HTMLElement).closest('button')
    if(b===follow)takeShot()
    else if(b && (b.dataset.mode==='physical')!==local) switchTo(!local)
  },{signal})
  panel.addEventListener('change',ev=>{
    const select=ev.target as HTMLSelectElement
    if(select.id==='mc-state') {state=Number(select.value);prepare()}
    if(select.id==='mc-experiment') {mode=select.value as Experiment;setupPhysical()}
  },{signal})
  panel.addEventListener('click',ev=>{
    const b=(ev.target as HTMLElement).closest('button')
    if(!b)return
    stopShot()
    const d=b.dataset
    if(d.bit!==undefined){
      const i=Number(d.bit)
      bits[i]^=1
      const index=variable.indexOf(i)
      setSlot(index<0?COMMAND:fieldSlots[index])
      prepare()
    } else if(d.preset){
      const halting=d.preset==='halt'
      bits=halting?[0,0,1,0,0]:[...example]
      state=halting?9:1
      setSlot(halting?COMMAND:1133)
      prepare()
    } else if(d.field!==undefined)setSlot(fieldSlots[Number(d.field)])
    else if(d.source!==undefined){selected=Number(d.source);lastTick=-1;clock.playing=false}
    else if(d.mark!==undefined)setSlot(Number(d.mark))
    else if(d.experiment){
      mode=d.experiment as Experiment
      if(!local) switchTo(true)
      else setupPhysical()
    } else if(d.host) {
      const t=clock.tick
      host=fromWolfram(Number(d.host)) as Host
      ctx.share(host)
      setupPhysical()
      setSlot(t)
    } else if(b.id==='mc-isolate'){solo=!solo;lastTick=-1}
    else if(b.id==='mc-origin')setSlot(selected)
    else if(b.id==='mc-back')switchTo(false)
    else if(b.id==='mc-replay'){setSlot(0);clock.playing=true}
    else if(b.id==='mc-end')setSlot(clock.max)
  },{signal})

  cam.onTap((x,y)=>{
    if(local){
      grid.pick(cam,x,y)
      lastTick=-1
    } else {
      const p=cam.unproject(x,y)
      const t=640-p.y/1.55
      const near=tickSlots.find(e=>Math.abs(e-t)*cam.scale<2.5)
      setSlot(Math.round(near??t))
    }
  })

  function frame(dt:number){
    const t=Math.round(THREE.MathUtils.clamp(clock.tick,0,clock.max))
    if(shot && shot.step>=0 && t===lastTick && !clock.playing &&
      revision===cam.revision && selected===shot.from)return
    const tracking=track()
    if(t===lastTick && revision===cam.revision)return
    revision=cam.revision
    shadow.hidden=cam.factor<1.22
    if(local) {
      grid.update(t)
      if(t!==lastTick) {
        $('#mc-site').textContent='('+grid.selected.join(', ')+')'
        $('#mc-statebit').textContent=grid.bit(t)?'Live':'Dead'
        $('#mc-background').textContent=t%2?'Live':'Dead'
      }
      annotate('cell',grid.cursor,grid.selected.join(', ')+'  ·  '+grid.bit(t),26,32)
    } else {
      if(lastTick!==t)renderTrace()
      if(!tracking && clock.playing && !reduced())phase=(phase+dt*.32)%1
      graph.track(tracking,selected)
      graph.update(t,selected,solo,phase,cam.scale,renderer.getPixelRatio())
      const show=selected>=0 && (t-selected)*cam.scale>46
      annotate('clock',coord(0),t*cam.scale>30 && selected!==0?'CLOCK  /  0':'',12,-10)
      annotate('source',coord(selected,0,22),show?'WRITE  /  '+selected:'',13,-12)
      const title=trace.writes[t]?'MARK':trace.probes[t]?'PROBE':'ROW'
      annotate('target',coord(t,0,22),title+'  /  '+t,14,12)
      const showSide=!tracking && show && (t-selected)*cam.scale>127
      const mid=(t+selected)/2, gap=(t-selected)/2
      annotate('left',coord(mid,-gap,22+gap*.85),showSide?'−'+gap+' Q':'',-16,0)
      annotate('right',coord(mid,gap,22+gap*.85),showSide?'+'+gap+' Q':'',16,0)
      annotate('axis',coord(768,-805),cam.factor<1.6?'SLOT 768':'',-15,0)
    }
    lastTick=t
    renderer.render(scene,cam.camera)
  }

  return {
    resize:(w,h,cx,cy)=>cam.resize(w,h,cx,cy),
    zoom:f=>{stopShot();cam.zoom(f)},
    resetView:()=>{stopShot();cam.reset()},
    frame,
    dispose(){
      empty(graph.group)
      empty(grid.group)
      shadow.remove()
      for(const tag of annotations.values()) tag.remove()
    },
  }
}
