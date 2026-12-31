import './controls.css'
import { icon } from '../icons'
import { toWolfram, fromWolfram } from '../numbering'
import type { Context, View } from '../scene'
import { waves, operation, operationAt, operations, describe, bits, orientation,
  type Site, type OperationRun, type Operation } from './model'
import { background, hosts, layout, physical, sampleCross, type Film } from './host'
import { Microscope } from './render'
import { table } from './art'

type Level = 0|1|2
const names = ['Centre','West','East','North','South']
const levels = ['Two waves', 'Operation', 'Host tile']
const family = (h: number) => h===252 ? 'Timed particles' : h===453 || h===461 ? 'Alternating plane' : 'Still wires'
const point = ({x,y}: Site) => '('+x+', '+y+')'
const at = (s: Site, n: number) => s.x + n * s.y
const control = (value: string, label: string, selected: boolean) =>
  '<option value="'+value+'" '+(selected?'selected':'')+'>'+label+'</option>'
const action = (id: string, label: string, active: boolean) =>
  '<button data-go="'+id+'" class="'+(active?'active':'')+'" aria-pressed="'+active+'">'+label+'</button>'

function words(old: number, incoming: number, expected: number) {
  return `<div class="ii-ports"><span>Previous</span><span>Incoming</span><span>Next</span>
    <b>${bits(old)}</b><b class="blue">${bits(incoming)}</b><b>${bits(expected)}</b></div>`
}

// Prefer a genuine collision. A user may also lock the exact instant
// instead, including steps in which the chosen operation is idle.
function findStep(frames: Uint8Array[], index: number, now: number) {
  let best = -Infinity, chosen = 0
  for (let t = 0; t < frames.length - 1; t++) {
    const a = frames[t][index]
    const score = (a === 3 ? 4 : a ? 2 : 0) - Math.abs(t-now)/frames.length
    if (score > best) { chosen = t; best = score }
  }
  return chosen
}

function chipAt(pos: Site) {
  // Inset coordinate system mirrors filterBoard in art.ts.
  const x = (100*(pos.x+.5-table.x)/table.side-23)/9
  const y = (100*(pos.y+.5-table.y)/table.side-23)/9
  return x>=0 && x<8 && y>=0 && y<8 ? {r:7-Math.floor(x), j:Math.floor(y)} : null
}

export default function mount(ctx: Context): View {
  const {clock, canvas, signal} = ctx
  const microscope = new Microscope(ctx.renderer)
  const tip = document.createElement('div')
  tip.className = 'ii-hud'
  tip.hidden = true
  ctx.overlay.append(tip)
  const panel = document.createElement('div')
  panel.className = 'ii'
  ctx.panel.append(panel)
  const get = (s: string) => panel.querySelector<HTMLElement>('[data-out="'+s+'"]')!

  // Store the small recipe for each lens, not its frame arrays. On ascent
  // the exact former run is regenerated and its cell and camera restored.
  type Parent = {
    target: number, start: number[], host: number, nextHost: number
    site: Site, tile: Site, pixel: Site
    name: Operation, old: number, incoming: number
    fromTick: number, fromStep: number, tick: number
    linked: boolean, focus: boolean, raw: boolean
    pose: ReturnType<Microscope['pose']>
    sample: ReturnType<typeof sampleCross>
    size: bigint, time: bigint, hosts: number[]
  }
  const stack: Parent[] = []
  let level: Level = 0
  const defaultHost = (target?:number) => target !== undefined && hosts.includes(target) ? target : 3824
  let host = ctx.host !== undefined && hosts.includes(ctx.host) ? ctx.host : defaultHost(ctx.rule)
  let nextHost = host===3824 ? 3312 : 3824
  let wave = waves(ctx.rule ?? 3312,[1,0,1,0,0])
  let site: Site = {x:35,y:63}, tile: Site = {x:6,y:6}, pixel: Site | null = null
  let op: OperationRun
  let film: Film
  let fromTick = 160, fromStep = 0
  let routes = true, trails = true, linked = true, focus = true, raw = false
  let previous = -1, previousRaw = false, needsRender = true
  let hover: Site | null = null
  const pointer = {x:0,y:0}
  let step = 1
  const scene = () => level === 0 ? wave : level === 1 ? op : film
  function selected() {return level === 0 ? site : level === 1 ? tile : pixel}
  function sourceTick() {
    const tick = level === 0 ? Math.min(199,clock.tick) : Math.min(20,clock.tick)
    if (!focus) return tick
    return level===0 ? findStep(wave.inputs,at(site,100),tick) : findStep(op.inputs,at(tile,13),tick)
  }
  function choosePixel() {
    // Start on a cell that actually changes during this film. Manual selection
    // is always available, including idle cells and all four boundaries.
    const w=film.width
    const middle=Math.floor(w/2)
    let best=Infinity, choice=middle*w+middle
    const first=new Set(film.frames[0])
    const later=new Set(film.frames[Math.floor(film.last/2)])
    for(const p of [...first,...later]) {
      if(first.has(p)===later.has(p)) continue
      const distance=Math.hypot(p%w-middle,Math.floor(p/w)-middle)
      if(distance<best) {choice=p;best=distance}
    }
    pixel={x:choice%w,y:Math.floor(choice/w)}
  }
  function attached() {
    const parent=stack[stack.length-1]
    return !parent || (wave.target===parent.host && parent.sample.seed.every((s,i)=>s===wave.start[i]))
  }
  function costs() {
    const {w,g}=layout(host)
    const parent=attached() ? stack[stack.length-1] : undefined
    return {size:(parent?.size??1n)*BigInt(1300*w),time:(parent?.time??1n)*BigInt(4200*g),
      hosts:[...(parent?.hosts??[]), host]}
  }
  function recurse() {
    if (!pixel || level!==2) return
    const sample=sampleCross(film,pixel.x,pixel.y,clock.tick)
    const nested=waves(host,sample.seed)
    if(nested.result!==sample.expected) throw Error('Re-encoded bit disagrees with host')
    stack.push({
      target:wave.target,start:wave.start,host,nextHost,site,tile,pixel,
      name:op.op,old:op.old,incoming:op.incoming,fromTick,fromStep,tick:clock.tick,
      pose:microscope.pose(),linked,focus,raw,sample,...costs()
    })
    wave=nested
    host=nextHost
    nextHost=host===3824 ? 3312 : 3824
    site={x:37-2*wave.r,y:57+2*wave.j}
    tile={x:6,y:6}
    pixel=null
    linked=true
    display(0,0)
    if (ctx.panel.parentElement) ctx.panel.parentElement.scrollTop=0
  }
  function ascend(){
    const last=stack.pop()
    if (!last) return
    host=last.host;nextHost=last.nextHost
    wave=waves(last.target,last.start)
    site=last.site;tile=last.tile
    fromTick=last.fromTick;fromStep=last.fromStep
    op=operation(last.name,site,last.old,last.incoming)
    linked=last.linked;focus=last.focus
    const p=at(tile,13)
    film=physical(host,op.gates[p],(site.x+tile.x)&1,(site.y+tile.y)&1,
      op.frames[fromStep][p],op.inputs[fromStep][p])
    pixel=last.pixel
    microscope.restore(last.pose)
    display(2,last.tick,false,last.raw)
    if (ctx.panel.parentElement) ctx.panel.parentElement.scrollTop=0
  }
  function mark() {
    microscope.mark(selected())
    needsRender=true
  }

  // Changing scale selects a clock and a frame. Keep the user's play/pause state
  // across both directions, including the transition to a nested wave block.
  function display(newLevel: Level, t: number, reset = true, showRaw = false) {
    level = newLevel
    const data=scene()
    clock.tick=t
    clock.max=data.last
    clock.hz = level===0 ? 12 : level===1 ? 3.5 : Math.max(9,Math.round(film.last/10))
    clock.unit=level===0?'Tick':level===1?'U step':'Step'
    clock.loop=true
    raw=showRaw && !clock.playing
    hide()
    if (reset) microscope.center()
    microscope.set(data,routes)
    mark()
    ctx.hint(level===0 ? 'Click a site to inspect · Drag to pan · Shift-drag to tilt · Scroll to zoom'
      : level===1 ? 'Click a tile · Double-click to open · Drag to pan · Shift-drag to tilt'
      : 'Click to select a cell · Double-click to re-encode it · Scroll to zoom')
    const parent=stack[stack.length-1]
    const back=ctx.tools.querySelector<HTMLButtonElement>('.ii-up')!
    back.hidden=!parent
    back.innerHTML=parent ? icon('back',14)+' Level '+stack.length+' · Rule '+toWolfram(parent.host)+' tile' : ''
    ctx.tools.querySelectorAll('.ii-mode button').forEach((b,i)=>{
      b.classList.toggle('active',i===level)
      b.setAttribute('aria-pressed',String(i===level))
    })
    controls()
    previous=-1
  }

  function configure(target: number, seed: number[], jump?: number) {
    wave = waves(target,seed)
    site = {x:37-2*wave.r,y:57+2*wave.j}
    display(0,jump ?? clock.tick,false)
  }
  function inspectOperation() {
    fromTick=sourceTick()
    const i=at(site,100)
    op=operation(operationAt(wave,site),site,wave.frames[fromTick][i],wave.inputs[fromTick][i])
    if (op.expected!==wave.frames[fromTick+1][i]) throw Error('Operation does not match its parent')
    linked=true
    tile=pickGate(op)
  }
  function pickGate(run: OperationRun): Site {
    // Pick an active gate near the centre, prioritising a veto event.
    let best=-Infinity, choice=84
    for (let p=0;p<169;p++) {
      if (!run.gates[p]) continue
      const score = run.inputs.some(pair=>pair[p]===3) ? 40 : run.inputs.some(pair=>pair[p]) ? 20 : 0
      const rank=score-Math.abs(p%13-6)-Math.abs(Math.floor(p/13)-6)
      if (rank>best) {best=rank;choice=p}
    }
    return {x:choice%13,y:Math.floor(choice/13)}
  }
  function inspectTile() {
    fromStep=sourceTick()
    const i=at(tile,13)
    film=physical(host,op.gates[i],(op.origin.x+tile.x)&1,(op.origin.y+tile.y)&1,
      op.frames[fromStep][i],op.inputs[fromStep][i])
    if (film.expected!==op.frames[fromStep+1][i]) throw Error('Tile does not match its parent')
    choosePixel()
  }
  function go(destination: Level) {
    if (level===destination) return
    if (destination<level) {
      display(destination,destination===0?fromTick:fromStep)
    } else {
      if (level===0) {
        inspectOperation()
        if (destination===2) {
          level=1
          clock.tick=0
        }
      }
      if (destination===2) inspectTile()
      display(destination,0)
    }
    if (ctx.panel.parentElement) ctx.panel.parentElement.scrollTop=0
  }
  function stepTo(tick: number) {
    clock.playing=false
    clock.tick=tick
    previous=-1
    mark()
  }
  function when() {
    const x=37-2*wave.r,y=72+2*wave.r
    return {x,y,turn:x+y+41,pass:259-x-(57+2*wave.j)}
  }
  function neighbourhood() {
    const {target,start,result}=wave
    return `<section class="section">
      <div class="ii-rulepair">
        <label class="label" for="ii-rule">Target rule</label>
        <label class="label" for="ii-host">Host rule</label>
        <input id="ii-rule" type="number" min="0" max="4095" step="1" value="${toWolfram(target)}" aria-label="Target Wolfram rule from 0 to 4095">
        <select id="ii-host">${hostChoices(host)}</select>
      </div>
      <div class="ii-preview">
        <div class="ii-input" aria-label="Five input bits">${start.map((a,i)=>
          `<button data-input="${i}" aria-label="${names[i]} bit" title="${names[i]}" aria-pressed="${!!a}" class="${a?'active':''}" style="grid-area:${['2/2','2/1','2/3','1/2','3/2'][i]}">${a}</button>`).join('')}</div>
        ${icon('arrow',20)}<div class="ii-result" aria-label="Next state" title="Next state">${result}</div>
      </div>
    </section>
    <section class="section">
      <div class="row"><span class="label">100 × 100 operations</span><span class="value" data-out="count"></span></div>
      <div class="ii-status" data-out="status"></div>
      <div class="ii-dots"><span class="blue"><i></i>East / south</span><span class="gold"><i></i>West / north</span></div>
    </section>`
  }
  function examples() {
    const {target}=wave
    const {turn,pass}=when()
    return fold('examples','Examples and timing',`
      <div class="ii-rules">${action('example','3474',target===3312)}${action('banks','3506 · Banks',target===3824)}</div>
      <div class="row"><button class="bare ii-jump" data-go="paper">Paper example</button>
        <button class="bare ii-jump" data-go="opposite">Opposite pair ${icon('right',13)}</button></div>
      <div class="ii-sweep">
        <button data-go="turn">Match A<small>${turn}</small></button>
        <button data-go="pass">Filter B<small>${pass}</small></button>
        <button data-go="reset">Reset<small>200</small></button>
      </div>`)
  }
  function logical() {
    const {origin,op:name,expected,old,incoming} = op
    const atLink=linked ? 'Tick '+fromTick+' → '+(fromTick+1) : 'Independent case'
    const flip=(origin.x+origin.y)%2
    return `<section class="section">
      <div class="row"><span class="label">${atLink}</span><button class="ii-jump bare" data-go="0">${icon('back',13)} Waves</button></div>
      <div class="row"><span class="ii-title">${describe(name)}</span><span class="value">${point(origin)}</span></div>
      ${words(old,incoming,expected)}
      <div class="ii-desc">Horizontal bit first. Main port ${flip?'vertical':'horizontal'}.</div>
    </section>
    <section class="section">
      <div class="row"><span class="label">13 × 13 tiles</span><span class="value" data-out="count"></span></div>
      <div class="ii-dots"><span class="blue"><i></i>Horizontal</span><span class="gold"><i></i>Vertical</span></div>
      <div class="ii-status" data-out="status"></div>
      <button data-go="end" class="ii-confirm bare">${icon('check',14)} All 26 exits and final masks agree</button>
    </section>`
  }
  function cases() {
    const {op:name,incoming}=op
    return fold('cases','Operation cases',`
      <div class="ii-segment"><label class="label" for="ii-case">Case</label><select id="ii-case" aria-label="Operation case">
        ${control('linked','Linked to waves',linked)}
        ${operations.map(n=>control(n,n,!linked&&name===n)).join('')}
      </select></div>
      ${linked?'':`<div class="ii-segment"><span class="label">Incoming</span><div class="segments">${[0,1,2,3].map(n=>action('pair'+n,bits(n),incoming===n)).join('')}</div></div>`}
    `)
  }
  function hostChoices(selected: number) {
    return hosts.map(n=>control(String(toWolfram(n)),toWolfram(n)+(n===3824?' · Banks':''),n===selected)).join('')
  }
  function chooseHost() {
    const {w,g}=layout(host)
    return `<div class="ii-segment"><label class="label" for="ii-host">Host rule</label>
      <select id="ii-host">${hostChoices(host)}</select></div>
      <div class="ii-desc">${family(host)} · ${w} × ${w} cells · ${g.toLocaleString('en-US')} steps</div>`
  }
  function chain() {
    const p=stack[stack.length-1]
    if (!p) return ''
    const ok=attached()
    return `<section class="section ii-breadcrumb">
      <div class="row"><span class="label">Level ${stack.length+1}</span><button class="bare ii-jump" data-go="ascend">${icon('back',13)} Parent tile</button></div>
      <div class="ii-desc">Rule ${toWolfram(p.host)} · ${point(p.pixel)} · Step ${p.sample.t} → ${p.sample.t+1} · ${ok?'Expected '+p.sample.expected:'Input changed'}</div>
      ${ok?'':'<button data-go="reattach">Restore sampled inputs</button>'}
    </section>`
  }
  function nextPanel() {
    return `<section class="section">
      <div class="row"><span class="label">Selected cell</span><span class="value" data-out="coords"></span></div>
      <div class="ii-status" data-out="value"></div>
      <div class="ii-segment"><label class="label" for="ii-next">Next host</label>
      <select id="ii-next">${hostChoices(nextHost)}</select></div>
      <button class="ii-call primary" data-go="descend">${icon('layers',14)} Re-encode in rule ${toWolfram(nextHost)} ${icon('right',14)}</button>
      <div class="ii-desc">Replays one local update using the cell and its four neighbours.</div>
    </section>`
  }
  function physicalPanel() {
    const {gate,expected,old,incoming}=film
    return `<section class="section">
      <div class="row"><span class="label">U step ${fromStep} → ${fromStep+1}</span><button class="ii-jump bare" data-go="1">${icon('back',13)} Operation</button></div>
      ${chooseHost()}
      <div class="row"><span class="ii-title">${gate?'Gate':'Pass'}</span><span class="value">${point(tile)}</span></div>
      ${words(old,incoming,expected)}
    </section>
    <section class="section">
      <div class="row"><span class="label">Physical cells</span><span class="value" data-out="count"></span></div>
      <div class="segments">${action('diff','Differences',!raw)}${action('raw','Raw · still',raw)}</div>
      <div class="ii-status" data-out="status"></div>
      <button class="ii-confirm bare" data-go="end">${icon('check',14)} All edge histories and reset agree</button>
    </section>
    ${nextPanel()}`
  }
  function fold(id:string,label:string,body:string) {
    return `<details class="panel-fold" id="ii-${id}"><summary>${label}</summary>
      <div class="ii-extra">${body}</div></details>`
  }
  function composition() {
    if (level!==2 && (!stack.length || !attached())) return ''
    const {size,time,hosts}=costs()
    return fold('costs','Full-plane costs',`
      <div class="ii-desc">Host rules from outer target to finest grid</div>
      <div class="value">${hosts.map(toWolfram).join(' → ')}</div>
      <div class="ii-desc">Each encoding multiplies the side length and the number of steps per target update.</div>
      <div class="value">${size.toLocaleString('en-US')} cells per side<br>${time.toLocaleString('en-US')} steps</div>
      <div class="ii-desc">The physical replay uses the recorded boundaries of a single tile.</div>`)
  }
  function guide() {
    if (level===0) return 'Table A checks west, centre and north. Table B filters east and south. Select a dot or cross in the inset to try those inputs.'
    if (level===1) return 'Diamonds are gates. Bars are passes. Bright beads show outgoing ones.'
    const high=film.ox===film.oy?'horizontal':'vertical'
    const base=host===252?'four-phase':host===453||host===461?'alternating':'empty'
    return `<div data-out="pixel"></div>Blue marks changes from the ${base} background. Compare additions and removals with step 0.<br>Horizontal bit first. The ${high} port is main. ${film.gate?'The main input reaches both exits only if the other input is zero.':'Only the other input continues. The main output is zero.'}`
  }
  function controls() {
    ctx.share(wave.target,host===defaultHost(wave.target)?undefined:host)
    const reading = [
      {file: 'optimisations', title: 'Cubic lookup', page: 5},
      {file: 'intrinsic', title: 'Street operations', page: 15},
      {file: 'intrinsic', title: 'Seams and reset', page: 16},
    ][level]
    // Keep expanded controls accessible when an input rebuilds this panel.
    const open=Array.from(panel.querySelectorAll('details[open]'),d=>d.id)
    panel.innerHTML=chain()+(level===0 ? neighbourhood() : level===1 ? logical() : physicalPanel())+
    (level===2 ? '' : `<section class="section">
      <div class="row"><span class="label">Selected ${level===0?'operation':'tile'}</span><span data-out="coords" class="value"></span></div>
      <div class="ii-status" data-out="selection"></div>
      ${level===1?chooseHost():''}
      <button class="primary ii-call" data-go="${level+1}">${icon('microscope',16)} <span data-out="inspect"></span> ${icon('right',14)}</button>
    </section>`)+
    composition()+(level===0?examples():level===1?cases():'')+
    fold('guide','Display and guide',`
    <div class="ii-controls">
      ${level!==2?`<label><input type="checkbox" id="ii-focus" ${focus?'checked':''}>Pick an active step</label>`:''}
      ${level===0?`<label><input type="checkbox" id="ii-routes" ${routes?'checked':''}>Routes</label>
      <label><input type="checkbox" id="ii-table" ${microscope.labels?'checked':''}>Table B</label>`:''}
      <label><input type="checkbox" id="ii-trails" ${trails?'checked':''}>${level===0?'Trails':level===1?'Highlight changes':'Mark removals'}</label>
    </div>
    <div class="ii-desc">${guide()}</div>
    <div class="ii-links"><a class="ii-foot" href="./papers/intrinsic/${reading.file}.pdf#page=${reading.page}" target="_blank" rel="noopener">${icon('book',14)} ${reading.title} · p. ${reading.page}</a>
    <button class="bare ii-jump" data-go="flat">${icon('grid',13)} Top view</button></div>`)
    for(const d of panel.querySelectorAll('details'))d.open=open.includes(d.id)
    previous=-1
  }

  function progress() {
    const t=clock.tick
    if(level===0) {
      const {turn,pass}=when()
      let count=0
      for(const p of wave.history[t]) count+=wave.frames[t][p]===3?2:1
      get('count').textContent=count+(count===1?' bit':' bits')
      get('status').textContent= t===200 ? 'Reset complete. Only the two storage bits for state '+wave.result+' remain.'
        : t<turn ? 'Table A checks eight combinations of the west, centre and north bits.'
        : t<pass ? 'Row '+wave.r+' turns north to meet the east and south guesses in table B.'
        : 'Row '+wave.j+' carries state '+wave.result+' to storage. Other bits clear by tick 200.'
    } else if(level===1) {
      const changed=op.frames[t].reduce((n,s,i)=>n+Number(op.frames[0][i]!==s),0)
      get('count').textContent=changed+' changed'
      get('status').textContent=t===0 ? 'Inputs enter as the previous outputs leave.'
        : t<21?'All exits stay silent through step 20.'
        : 'Both masks match the new outputs.'
    } else {
      get('count').textContent=film.frames[t].length.toLocaleString('en-US')+' Δ'
      get('status').textContent=raw ? 'White cells are live. Play restores differences.'
        : 'Blue shows differences. Cyan marks additions'+(trails?' and gold marks removals.':'.')
      if(pixel) {
        const sample=sampleCross(film,pixel.x,pixel.y,t)
        get('pixel').textContent='Selected cell · '+pixelInfo(pixel)
        get('coords').textContent=point(pixel)
        get('value').textContent='Step '+sample.t+' → '+(sample.t+1)+' · State '+sample.seed[0]+' → '+sample.expected
      }
    }
    if(level!==2){
      const active=sourceTick(), parent=level===0 ? wave : op, s=level===0 ? site : tile
      const i=at(s,parent.width)
      get('coords').textContent=point(s)
      get('selection').textContent=(level===0 ? describe(operationAt(wave,site)) : op.gates[i]?'Gate':'Pass')+
        '  ·  '+bits(parent.inputs[active][i])+' in  →  '+bits(parent.frames[active+1][i])+' out'
      get('inspect').textContent=(level===0 ? 'Open operation' : 'Open tile')+' · '+active+' → '+(active+1)
    }
  }
  function pixelInfo(s: Site) {
    const bg=(background(host,clock.tick) >> orientation(s.x,s.y)) & 1
    const delta=film.frames[clock.tick].includes(at(s,film.width))
    const live=bg ^ Number(delta)
    return (live?'1 live':'0 dead')+' · background '+bg
  }

  ctx.tools.innerHTML=`<div class="segments ii-mode" aria-label="Simulation scale">${levels.map((v,i)=>
    `<button data-go="${i}">${icon(i===0?'wave':i===1?'grid':'cells',14)}${v}</button>`).join('')}</div>`
  ctx.tools.insertAdjacentHTML('beforeend','<button hidden class="ii-up" data-go="ascend"></button>')
  function sandbox(name: Operation, pair: number) {
    op=operation(name,op.origin,op.old,pair)
    linked=false
    tile=pickGate(op)
    display(1,0,false)
  }
  function onAction(ev: MouseEvent) {
    const button = (ev.target as Element).closest('button')
    if (!button) return
    const d=button.dataset, cmd=d.go
    if (d.input!==undefined) {
      const seed=wave.start.slice()
      seed[Number(d.input)] ^= 1
      configure(wave.target,seed)
    } else if (cmd==='0'||cmd==='1'||cmd==='2') go(Number(cmd) as Level)
    else if (cmd==='example'||cmd==='banks') configure(cmd==='banks'?3824:3312,wave.start)
    else if (cmd==='descend') recurse()
    else if (cmd==='ascend') ascend()
    else if (cmd==='reattach') {
      const p=stack[stack.length-1]
      if(p) configure(p.host,p.sample.seed,0)
    }
    else if (cmd==='paper') configure(3312,[1,0,1,0,0],150)
    else if (cmd==='opposite') configure(wave.target,[1,1,1,0,0],161)
    else if (cmd==='turn') {site={x:when().x,y:when().y};stepTo(when().turn)}
    else if (cmd==='pass') {site={x:when().x,y:57+2*wave.j};stepTo(when().pass)}
    else if (cmd==='reset') {site={x:7-2*wave.result,y:52+2*wave.result};stepTo(200)}
    else if (cmd==='end') stepTo(clock.max)
    else if (cmd==='flat') {microscope.flat();needsRender=true}
    else if (cmd==='raw' || cmd==='diff') {
      raw=cmd==='raw'
      if(raw) clock.playing=false
      controls()
    } else if (cmd?.startsWith('pair')) sandbox(op.op,Number(cmd.slice(4)))
  }
  ctx.tools.addEventListener('click',onAction,{signal})
  panel.addEventListener('click',onAction,{signal})
  panel.addEventListener('change',event=>{
    const el=event.target as HTMLInputElement
    switch(el.id){
      case 'ii-rule':
        if(el.validity.valid && el.value!=='') configure(fromWolfram(Number(el.value)),wave.start)
        else el.value=String(toWolfram(wave.target))
        break
      case 'ii-next':
        nextHost=fromWolfram(Number(el.value))
        controls()
        break
      case 'ii-host':
        host=fromWolfram(Number(el.value))
        if(level!==2) controls()
        else {
          const ratio=clock.tick/film.last
          inspectTileAtCurrentHost()
          display(2,Math.round(film.last*ratio),false)
        }
        break
      case 'ii-case':
        if(el.value==='linked'){
          const p=at(site,100)
          op=operation(operationAt(wave,site),site,wave.frames[fromTick][p],wave.inputs[fromTick][p])
          linked=true
          tile=pickGate(op)
          display(1,0,false)
        } else sandbox(el.value as Operation,op.incoming)
        break
      case 'ii-table': microscope.filterVisible(el.checked);needsRender=true;break
      case 'ii-trails': trails=el.checked;previous=-1;break
      case 'ii-routes': routes=el.checked;microscope.set(wave,routes);previous=-1;break
      case 'ii-focus': focus=el.checked;previous=-1;break
    }
  },{signal})
  function inspectTileAtCurrentHost() {
    film=physical(host,film.gate,film.ox,film.oy,film.old,film.incoming)
    choosePixel()
  }

  function hide(){
    tip.hidden=true
    hover=null
    microscope.mark(null,true)
    needsRender=true
  }
  function isTable(p: Site) {
    return level===0 && microscope.labels && p.x>=table.x && p.x<table.x+table.side && p.y>=table.y && p.y<table.y+table.side
  }
  function tooltip(s: Site){
    let title='', detail=''
    if(isTable(s)){
      const rec=chipAt(s)
      if(!rec) {title='Table B';detail='Choose a dot or a veto'}
      else{
        const {r,j}=rec
        title='Column '+r+' · Row '+j
        detail=(wave.kinds[37-2*r+100*(57+2*j)]?'× Veto':'● Pass')+' · Click to try inputs'
      }
    } else if(level===2){
      title='Cell '+point(s)
      detail=pixelInfo(s)
    } else {
      const run = level===0 ? wave : op
      const k = at(s,run.width)
      const name = level===0 ? describe(operationAt(wave,s)) : op.gates[k]?'Gate':'Pass'
      title=name+' '+point(s)
      const t=clock.tick
      detail='Now '+bits(run.frames[t][k])
      if(t<run.last) detail+=' · In '+bits(run.inputs[t][k])+' → '+bits(run.frames[t+1][k])
    }
    tip.innerHTML='<b>'+title+'</b><span>'+detail+'</span>'
    tip.hidden=false
    tip.style.left=Math.min(ctx.stage.clientWidth-tip.offsetWidth-8,pointer.x+16)+'px'
    tip.style.top=Math.min(ctx.stage.clientHeight-tip.offsetHeight-8,pointer.y+14)+'px'
  }
  function pick(p: Site) {
    if(isTable(p)){
      const cell=chipAt(p)
      if (cell) {
        const {r,j}=cell
        configure(wave.target,[r&1,(r>>1)&1,(j>>1)&1,r>>2,j>>2],259-(37-2*r)-(57+2*j))
        site={x:37-2*r,y:57+2*j}
        mark()
      }
      return
    }
    if(level===0) site=p
    else if(level===1) tile=p
    else pixel=p
    previous=-1
    mark()
  }

  const touches=new Map<number,Site>()
  let gesture=false, rotation=false, distance=0
  let lastTap={x:0,y:0,t:-1e4}
  const local=(ev: MouseEvent) => {
    const box=canvas.getBoundingClientRect()
    return {x:ev.clientX-box.left,y:ev.clientY-box.top}
  }
  const pinch=()=>{
    const [a,b]=Array.from(touches.values())
    return Math.hypot(a.x-b.x,a.y-b.y)
  }
  canvas.addEventListener('pointerdown', ev=>{
    canvas.setPointerCapture(ev.pointerId)
    hide()
    const p=local(ev)
    touches.set(ev.pointerId,p)
    if(touches.size===1){
      gesture=false
      rotation=ev.shiftKey || ev.button===2
      step=0
    } else if(touches.size===2){
      gesture=true
      distance=pinch()
    }
  },{signal})
  canvas.addEventListener('contextmenu',ev=>ev.preventDefault(),{signal})
  canvas.addEventListener('pointermove',ev=>{
    const p=local(ev)
    pointer.x=p.x;pointer.y=p.y
    const prev=touches.get(ev.pointerId)
    if(prev){
      const dx=p.x-prev.x,dy=p.y-prev.y
      touches.set(ev.pointerId,p)
      step+=Math.abs(dx)+Math.abs(dy)
      if(step>4) gesture=true
      if(!gesture) return
      canvas.style.cursor='grabbing'
      if(touches.size>=2){
        const [a,b]=Array.from(touches.values())
        const d=pinch()
        if(distance>1 && d>1) microscope.zoom(d/distance,(a.x+b.x)/2,(a.y+b.y)/2)
        distance=d
      }else if(rotation) microscope.rotate(dx,dy)
      else microscope.pan(dx,dy)
      mark()
      return
    }
    hover=microscope.hit(p.x,p.y)
    canvas.style.cursor=hover?'pointer':'grab'
    if(hover){
      microscope.mark(isTable(hover)?null:hover,true)
      tooltip(hover)
      needsRender=true
    }else hide()
  },{signal})
  canvas.addEventListener('pointerup',ev=>{
    if(!touches.delete(ev.pointerId)) return
    const p=local(ev)
    canvas.style.cursor='grab'
    if(gesture||rotation) return
    const hit=microscope.hit(p.x,p.y)
    if(!hit) return
    const twice=performance.now()-lastTap.t<380 && Math.hypot(p.x-lastTap.x,p.y-lastTap.y)<7
    const tablePick=isTable(hit)
    pick(hit)
    if(twice && !tablePick && level<2) {
      go(level===0?1:2)
      lastTap.t=-1e4
    } else if(twice && level===2) {
      recurse()
      lastTap.t=-1e4
    } else lastTap={...p,t:performance.now()}
  },{signal})
  canvas.addEventListener('pointercancel',ev=>{touches.delete(ev.pointerId);hide()},{signal})
  canvas.addEventListener('pointerleave',hide,{signal})
  canvas.addEventListener('wheel',ev=>{
    ev.preventDefault()
    hide()
    const p=local(ev)
    const delta=ev.deltaY*(ev.deltaMode===1?16:1)
    microscope.zoom(Math.exp(-Math.max(-260,Math.min(260,delta))*.002),p.x,p.y)
    mark()
  },{passive:false,signal})
  microscope.home()
  display(0,141)
  return {
    resize(w,h,cx,cy){microscope.resize(w,h,cx,cy);mark()},
    zoom(factor){microscope.zoom(factor);mark()},
    resetView(){microscope.home();mark()},
    frame(){
      if(raw&&clock.playing) {raw=false;controls()}
      if(previous!==clock.tick || raw!==previousRaw) {
        previous=clock.tick;previousRaw=raw
        microscope.draw(clock.tick,trails,raw)
        progress()
        if(hover) tooltip(hover)
        needsRender=true
      }
      if(needsRender){microscope.render();needsRender=false}
    },
    dispose(){microscope.dispose();tip.remove();panel.remove()}
  }
}
