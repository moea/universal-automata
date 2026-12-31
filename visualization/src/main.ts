import './styles.css'
import {WebGLRenderer} from 'three'
import type {Clock,Context,Slug,View} from './scene'
import {icon,type Icon} from './icons'
import {readRule,ruleQuery,toWolfram,wolframBits} from './numbering'

const $=<T extends HTMLElement=HTMLElement>(sel:string)=>document.querySelector<T>(sel)!
const scenes = {
 machine: {paper:'Finite-start computation',name:'Machine',deck:'Finite starts on a single diagonal',accent:'#ffbf77',pdf:'finite-start',page:11,
   text:'One diagonal carries both the clock and the tape. Each write returns at delays that are powers of two. Earlier writes can cancel one another, so the controller must choose the moments at which to listen.',
   try:'Follow a write into the memory and look for its echo. Change an input bit and see which samples change. The slot model skips the enormous distances travelled by physical particles.',
   source:'lean/Strong/README.md'},
 intrinsic:{paper:'Intrinsic universality',name:'Universe',deck:'Thirteen hosts, one programmable simulation',accent:'#acaaff',pdf:'intrinsic',page:7,
   text:'Each cell of a simulated world becomes a square of smaller machines. Two waves select the new state, then reset the workspace for the next update.',
   try:'Change the five inputs. Inspect an operation, then its underlying physical tile. Each scale has its own clock and boundary conditions. A replay of one tile is a local witness.',
   source:'lean/Universal/README.md'},
 atlas:{paper:'Planar census',name:'Atlas',deck:'4,096 rules · 2,080 exchange classes',accent:'#ffc484',pdf:'census',page:3,
   text:'Each miniature evolves a different rule from the same seed on a periodic square. Each entry in Transitions decides whether the centre will be live at the next tick. B means birth and S means survival. With two live neighbours, a marks an adjacent pair and o an opposite pair.',
   try:'Enter 595 and open Transitions. Turn on birth with two opposite neighbours. This adds 8 to the rule number, giving 603. Try One bit away to see which other changes affect this seed.',
   source:'lean/Rule54/aliases.csv'},
 transfer:{paper:'Planar census',name:'296 worlds',deck:'The direct encodings of Rule 54',accent:'#78e1d3',pdf:'census',page:9,
   text:'Theorem 3 gives direct encodings of the same elementary Rule 54 row in 296 planar classes. Some store one bit in a repeated column. Others need two columns and an extra tick to complete the update.',
   try:'Compare the row you recover from a host with the original Rule 54 evolution. In a two-tick code the intermediate picture need not encode a row at all. The other 39 classes in the census use circuits or intrinsic simulations.',
   source:'lean/Rule54/Direct54.lean'},
 detector:{paper:'Elementary Rule 54',name:'Eight probes',deck:'A halting pattern in Rule 54',accent:'#87e6cb',pdf:'rule54',page:10,
   text:'For the Rule 54 inputs of Theorem 3, eight simultaneous observations suffice to recognize halting. These observations can span trillions of cells. The detector compares distant windows with one shared clock.',
   try:'Look for a competing alignment. Compare the bits at the station, the train ends and the program marker. The examples show local evidence. The separation argument for all times is in the paper.',
   source:'lean/Rule54/Unrestricted.md'}
}
const canvas=$<HTMLCanvasElement>('#world')
const stage=$('#stage')
const loading=$('#loading')
const guide=$<HTMLDialogElement>('#guide')
const speed=$<HTMLSelectElement>('#speed')
const bar=$<HTMLInputElement>('#time')
for(const el of document.querySelectorAll<HTMLElement>('[data-icon]'))el.outerHTML=icon(el.dataset.icon as Icon,17)
canvas.addEventListener('webglcontextcreationerror',()=>{
 loading.textContent='The simulations need WebGL 2. Enable hardware acceleration or try another browser.'
})
const renderer = new WebGLRenderer({canvas,alpha:true,antialias:true,powerPreference:'high-performance'})
const mobile=matchMedia('(max-width:900px)')
const reduce=matchMedia('(prefers-reduced-motion:reduce)')
const loaders=import.meta.glob<{default:(ctx:Context)=>View}>('./*/index.ts')
let slug:Slug='atlas', view:View|undefined, ctl:AbortController|undefined
const clock:Clock={tick:0,max:256,playing:false,hz:6,loop:true,unit:'Tick',replay}
let partial=0,lastTick=-1,lastPlaying:boolean|undefined
let lastMax=0,lastFrame=-1
let selectedRule:number|undefined
function size(){
 const w=stage.clientWidth,h=stage.clientHeight
 renderer.setPixelRatio(Math.min(devicePixelRatio,2,Math.sqrt(3800000/(w*h))))
 renderer.setSize(w,h,false)
 const right=document.body.classList.contains('no-panel')||mobile.matches?0:w-$('#inspector').offsetLeft
 view?.resize(w,h,(w-right)/2,h*.5 + (w<=690?20:-7))
}
function inspector(on:boolean){
 document.body.classList.toggle('no-panel',!on)
 $('#inspect').setAttribute('aria-expanded',String(on))
 size()
}
function ruleNotes(){
 if(selectedRule===undefined)return ''
 const n=toWolfram(selectedRule)
 const weights=wolframBits.map((_,i)=>1<<i).filter(w=>n&w)
 const result=weights.length>1 ? weights.join(' + ')+' = '+n : String(n)
 const explanation=slug==='atlas'
  ? '<h3>How to read rule '+n+'</h3><p>Add the weights of the entries switched on in Transitions. In Wolfram’s order, the sum is '+result+'.</p>'
  : ''
 return explanation+'<p>Wolfram rule '+n+' has identifier '+selectedRule+' in Lean and the data files.</p>'
}
function showNotes(){
 const band=slug==='detector'&&!!document.querySelector('[data-exp="1"].active')
 const scene=band?{...scenes.transfer,name:'Band cut',page:11,source:'lean/Rule54/SparseBand.lean',
   text:'A periodic column code carries the input through the entire height of the plane. To keep just one copy, find an interface whose adjacent rows are independent of the input at every tick.',
   try:'Drag the cut through a data row to break the agreement. With rule 2142, the rows on each side of a cut after row 2 stay independent of the input.'}:scenes[slug]
 $('#notes-content').innerHTML=`<button class="close icon bare" aria-label="Close">${icon('close',20)}</button>
  <div class="label">Field notes &nbsp; / &nbsp; ${scene.paper}</div><h2>${scene.name}</h2>
  <p>${scene.text}</p>
  ${ruleNotes()}
  <h3>Explore</h3><p>${scene.try}</p>
  ${slug==='atlas'?'<h3>How to read the terrain</h3><p>Birth runs across the matrix and survival down it, both in Gray-code order. Height and colour measure the mean fraction of unlike neighbouring pairs over ticks 12–17 of this seed. Blue is low, gold high. Tile lights show differences from an initially empty plane evolving under the same rule. The inspector shows actual live cells.</p><h3>Other views</h3><p>One bit away compares all twelve single-bit changes to the selected rule. Exchange keeps one representative per pair. Activity orders the same measurements outwards in a spiral. Families groups rules by their role in the census. A finite run alone cannot establish universality. Cook is conditional. Unclassified means outside the listed constructions.</p>':''}
  <h3>Keyboard</h3><p>Space to play or pause. Arrow keys move by one tick. R restarts the clock. I toggles the inspector. Use + and − to zoom, 0 to recenter and F for fullscreen.</p>
  <a href="./papers/${scene.pdf}/${scene.pdf}.pdf#page=${scene.page}" target="_blank" rel="noopener">Read the paper · PDF ${icon('external')}</a>
  <a href="https://github.com/moea/universal-automata/blob/d7efbb3ebc46404ab6ccbe2e8cc1f9cdba9a351d/${scene.source}" target="_blank" rel="noopener">Proofs and data ${icon('external')}</a>
  <p>Research by Moe Aboulkheir · 2026</p>`
 $('#notes-content .close').onclick=()=>guide.close()
 guide.showModal()
}
function url(next:Slug,rule?:number,host?:number){return '#'+next+ruleQuery(rule,host)}
function navigate(next:Slug,rule?:number){
 if(location.hash===url(next,rule))return
 location.hash=url(next,rule)
}
function sync(){
 if(lastPlaying!==clock.playing){
  lastPlaying=clock.playing
  const label=clock.playing?'Pause':'Play'
  $('#play').innerHTML=icon(clock.playing?'pause':'play',15)
  $('#play').title=label+' (Space)'
  $('#play').setAttribute('aria-label',label)
 }
 const shown=clock.renderedTick??clock.tick
 if(clock.tick!==lastTick||lastMax!==clock.max||shown!==lastFrame){
  lastFrame=shown
  lastMax=clock.max;lastTick=clock.tick
  $('#tick').textContent=String(shown)
  bar.max=String(clock.max);bar.value=String(clock.tick)
  bar.style.setProperty('--progress',100*clock.tick/(clock.max||1)+'%')
 }
 if($('#unit').textContent!==clock.unit)$('#unit').textContent=clock.unit
}
async function load(){
 const [path,query]=location.hash.slice(1).split('?')
 slug=Object.hasOwn(scenes,path)?path as Slug:'atlas'
 const params=new URLSearchParams(query)
 const rule=readRule(params),host=readRule(params,'host')
 selectedRule=undefined
 function share(id?:number,host?:number){
  selectedRule=id
  // Leave bare entry points alone until the visitor changes the selection.
  if(!view && rule===undefined)return
  const hash=url(slug,id,host)
  if(location.hash!==hash)history.replaceState(history.state,'',hash)
 }
 const s=scenes[slug]
 document.title='Automata · '+s.name
 ctl?.abort();view?.dispose();view=undefined
 renderer.setAnimationLoop(null)
 renderer.setRenderTarget(null)
 renderer.resetState()
 renderer.setClearColor(0,0);renderer.clear()
 renderer.autoClear=true;canvas.style.cursor=''
 const controller=ctl=new AbortController()
 document.body.dataset.scene=slug
 document.documentElement.style.setProperty('--accent',s.accent)
 for(const a of document.querySelectorAll('nav a'))a.toggleAttribute('aria-current',a.getAttribute('href')==='#'+((slug==='detector'||slug==='transfer')?'atlas':slug))
 $('#eyebrow').textContent=s.paper
 if(slug==='detector'||slug==='transfer')$('#eyebrow').innerHTML='<a style="pointer-events:auto" href="#atlas">'+icon('back',14)+' Back to Atlas</a>'
 $('h1').textContent=s.name;$('#deck').textContent=s.deck
 for(const id of ['tools','overlay','panel','hint'])$('#'+id).replaceChildren()
 $('#inspector').scrollTop=0
 Object.assign(clock,{tick:0,renderedTick:undefined,max:256,playing:true,loop:true,hz:6,unit:'Tick'})
 partial=0;lastTick=-1;speed.value='1'
 loading.hidden=false;loading.textContent='Preparing the simulation…'
 inspector(!mobile.matches)
 const factory=loaders['./'+slug+'/index.ts']
 try{
  if(!factory)throw Error('Scene still being prepared')
  const {default:mount}=await factory()
  if(controller.signal.aborted)return
  view=mount({renderer,canvas,stage,overlay:$('#overlay'),tools:$('#tools'),panel:$('#panel'),clock,signal:controller.signal,accent:s.accent,rule,host,navigate,share,hint:text=>$('#hint').textContent=text})
  if(reduce.matches)clock.playing=false
  $('.zoom').hidden=!view.zoom&&!view.resetView
  $('#zoomin').hidden=$('#zoomout').hidden=!view.zoom;$('#fit').hidden=!view.resetView
  size();sync();view.frame(0);loading.hidden=true
 }catch(e){loading.textContent='Unable to load this scene. '+String(e);console.error(e)}
}
function step(n:number){
 clock.playing=false;partial=0;clock.tick=Math.min(clock.max,Math.max(0,clock.tick+n));sync()
}
function replay(){
 clock.tick=0
 clock.renderedTick=undefined
 clock.playing=true
 // Start timing on the first rendered frame so even 4× playback shows tick zero.
 partial=0;last=undefined
 sync()
}
function play(){
 if(!clock.playing&&clock.tick>=clock.max)clock.tick=0
 clock.playing=!clock.playing;sync()
}
function fullscreen(){
 if(document.fullscreenElement)void document.exitFullscreen()
 else document.documentElement.requestFullscreen?.().catch(()=>{})
}
$('#restart').onclick=()=>step(-clock.tick)
$('#play').onclick=play
$('#step').onclick=()=>step(1)
bar.oninput=()=>step(Number(bar.value)-clock.tick)
$('#inspect').onclick=()=>inspector(document.body.classList.contains('no-panel'))
$('#zoomin').onclick=()=>view?.zoom?.(1.25)
$('#zoomout').onclick=()=>view?.zoom?.(.8)
$('#fit').onclick=()=>view?.resetView?.()
$('#notes').onclick=showNotes
$('#full').onclick=fullscreen
if(!document.fullscreenEnabled)$('#full').hidden=true
document.onfullscreenchange=()=>{$('#full').innerHTML=icon(document.fullscreenElement?'shrink':'expand',18)}
guide.onclick=e=>{if(e.target===guide)guide.close()}
window.addEventListener('keydown',e=>{
 if(document.querySelector('dialog[open]')||e.ctrlKey||e.metaKey||e.altKey||e.defaultPrevented||(e.target as HTMLElement)?.matches('input,select,button:focus-visible,summary:focus-visible,textarea'))return
 switch(e.key.toLowerCase()){
 case ' ':play();break
 case 'r':step(-clock.tick);break
 case 'arrowleft':step(-1);break
 case 'arrowright':step(1);break
 case 'i':$('#inspect').click();break
 case '0':view?.resetView?.();break
 case '=':case '+':view?.zoom?.(1.25);break
 case '-':view?.zoom?.(.8);break
 case 'f':fullscreen();break
 case '?':showNotes();break
 default:return
 }
 e.preventDefault()
})
window.addEventListener('hashchange',load)
new ResizeObserver(size).observe(stage)
mobile.addEventListener('change',()=>inspector(!mobile.matches))
let last:number|undefined
function frame(now:number){
 const dt=Math.min(.1,Math.max(0,(now-(last??now))/1000));last=now
 if(view&&!guide.open){
  if(clock.playing){
   partial+=dt*clock.hz*Number(speed.value)
   const inc=Math.floor(partial);partial-=inc;clock.tick+=inc
   if(clock.tick>clock.max){
    if(clock.loop)clock.tick%=clock.max+1
    else{clock.tick=clock.max;clock.playing=false}
   }
  }
  view.frame(dt);sync()
 }
 requestAnimationFrame(frame)
}
load()
requestAnimationFrame(frame)
