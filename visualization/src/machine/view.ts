import * as THREE from 'three'
import {RoundedBoxGeometry} from 'three/addons/geometries/RoundedBoxGeometry.js'
import type { Experiment, Host, Point } from './model'
import type { Context } from '../scene'
import type { trajectory } from './flight'
import { LAST, key, lattice, physical, position, type Trace } from './model'

const A = 1.1, B = 1.55
const origin = new THREE.Vector3()
const vec = (x:number, y:number, z=0) => new THREE.Vector3(x,y,z)
export const coord = (slot:number, i=0, lift=0) => vec(i*A, (640-slot)*B, lift)
const ink = 0x677b94, brass = 0xe89448, gold = 0xffca82
const add = THREE.AdditiveBlending
export function empty(group: THREE.Group) {
  group.traverse(item => {
    if (item instanceof THREE.Mesh || item instanceof THREE.Line || item instanceof THREE.Points) {
      if (item instanceof THREE.InstancedMesh) item.dispose()
      item.geometry.dispose()
      if (Array.isArray(item.material)) item.material.forEach(m => m.dispose())
      else item.material.dispose()
    }
  })
  group.clear()
}

function lines(group:THREE.Group, points:THREE.Vector3[], color:number, opacity:number) {
  const g = new THREE.BufferGeometry().setFromPoints(points)
  const m = new THREE.LineBasicMaterial({color, transparent:true, opacity, blending:add, depthWrite:false})
  const l = new THREE.LineSegments(g,m)
  group.add(l)
  return l
}

// Constant screen-space light falloff; the additive pass is local to each
// phosphor. Raw sRGB output matches the colors of the HTML scale labels.
const pointFrag = [
  'varying vec3 rgb; varying float strength;',
  'void main(){',
  '  vec2 v=gl_PointCoord*2.0-1.0;',
  '  float f=dot(v,v);',
  '  if(f>1.0) discard;',
  '  float p=0.69*exp(-13.0*f)+0.22*exp(-4.0*f)+0.09*exp(-1.8*f);',
  '  gl_FragColor=vec4(rgb,p*strength);',
  '}',
].join('\n')

function pulse(group:THREE.Group, radius:number, color: string, alpha=1) {
  const g = new THREE.BufferGeometry().setFromPoints([origin])
  const mat = new THREE.ShaderMaterial({
    transparent:true, depthWrite:false, blending:add,
    uniforms:{light:{value:new THREE.Vector3(...color.split(',').map(Number))}, size:{value:radius}, alpha:{value:alpha}},
    vertexShader:[
      'uniform vec3 light; uniform float size,alpha;',
      'varying vec3 rgb; varying float strength;',
      'void main(){',
      '  gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.0);',
      '  gl_PointSize=size; rgb=light; strength=alpha;',
      '}',
    ].join('\n'),
    fragmentShader:pointFrag,
  })
  const star = new THREE.Points(g,mat)
  group.add(star)
  return star
}

export class Camera {
  readonly camera = new THREE.OrthographicCamera(-1,1,1,-1,1,15000)
  revision=0; width=1; height=1; cx=0; cy=0; scale=1; factor=1
  private tilt=0.33; private yaw=-0.08
  private center=vec(0,0)
  private local=false
  private pointer = new Map<number,THREE.Vector2>()
  private motion=0
  private tap:(x:number,y:number)=>void=()=>{}
  private box=[3000,2240]
  private ray = new THREE.Raycaster()
  private plane = new THREE.Plane(vec(0,0,1))
  constructor(ctx:Context) {
    const canvas=ctx.canvas, opts={signal:ctx.signal}
    const coords=(e:PointerEvent|WheelEvent)=>{
      const r=canvas.getBoundingClientRect()
      return new THREE.Vector2(e.clientX-r.left,e.clientY-r.top)
    }
    canvas.addEventListener('pointerdown', e=>{
      if(e.button!==0 && e.button!==2) return
      this.pointer.set(e.pointerId,coords(e))
      this.motion=this.pointer.size>1?100:0
      canvas.setPointerCapture(e.pointerId)
    },opts)
    canvas.addEventListener('pointermove', e=>{
      const old = this.pointer.get(e.pointerId)
      if(!old) return
      const next=coords(e)
      this.motion+=next.distanceTo(old)
      if(this.pointer.size===2) {
        const other = [...this.pointer.values()].find(v=>v!==old)!
        this.zoom(next.distanceTo(other)/Math.max(1,old.distanceTo(other)), other.x,other.y)
      } else if(e.shiftKey || e.buttons===2 || this.factor>1.08 && !e.altKey) {
        this.center.add(this.unproject(old.x,old.y).sub(this.unproject(next.x,next.y)))
      } else {
        this.yaw += (next.x-old.x)*0.005
        this.tilt=THREE.MathUtils.clamp(this.tilt+(next.y-old.y)*0.005,0,1.26)
      }
      this.pointer.set(e.pointerId,next)
      this.apply()
    },opts)
    canvas.addEventListener('pointerup',e=>{
      if(this.pointer.delete(e.pointerId) && this.motion<5) {
        const p=coords(e)
        this.tap(p.x,p.y)
      }
    },opts)
    canvas.addEventListener('lostpointercapture',e=>this.pointer.delete(e.pointerId),opts)
    canvas.addEventListener('contextmenu',e=>e.preventDefault(),opts)
    canvas.addEventListener('wheel',e=>{
      e.preventDefault()
      const p=coords(e)
      this.zoom(Math.exp(-e.deltaY*(e.deltaMode ? .035 : .0014)),p.x,p.y)
    },{...opts,passive:false})
  }
  onTap(fn:(x:number,y:number)=>void){this.tap=fn}
  unproject(x:number,y:number){
    this.ray.setFromCamera(new THREE.Vector2(2*x/this.width-1,1-2*y/this.height),this.camera)
    return this.ray.ray.intersectPlane(this.plane,new THREE.Vector3()) || this.center.clone()
  }
  screen(p:THREE.Vector3) {
    const ndc=p.clone().project(this.camera)
    return new THREE.Vector2((1+ndc.x)*this.width/2,(1-ndc.y)*this.height/2)
  }
  zoom(factor:number,x=this.cx,y=this.cy) {
    const prev=this.unproject(x,y)
    this.factor=THREE.MathUtils.clamp(this.factor*factor,.45,24)
    this.apply()
    this.center.add(prev.sub(this.unproject(x,y)))
    this.apply()
  }
  resize(w:number,h:number,cx:number,cy:number){
    this.width=w; this.height=h; this.cx=cx; this.cy=cy
    this.apply()
  }
  reset(local=this.local, span=this.box) {
    this.box=span; this.local=local; this.factor=1
    this.center.set(0,0,0)
    this.tilt=local?.68:.33
    this.yaw=local?-.42:-.08
    this.apply()
  }
  pose() {
    return {center:this.center.clone(),yaw:this.yaw,tilt:this.tilt,factor:this.factor}
  }
  follow(base:ReturnType<Camera['pose']>,p:ReturnType<typeof trajectory>) {
    // The projection of the lifted guide onto the memory plane is the
    // discrete ray. Aim between both, so the column underneath stays visible.
    const target=coord(p.when,p.x,15+.93*p.x)
    const yaw=THREE.MathUtils.euclideanModulo(base.yaw+Math.PI,Math.PI*2)-Math.PI
    this.center.copy(base.center).lerp(target,p.weight)
    this.yaw=THREE.MathUtils.lerp(yaw,p.yaw,p.weight)
    this.tilt=THREE.MathUtils.lerp(base.tilt,p.tilt,p.weight)
    this.factor=THREE.MathUtils.lerp(base.factor,p.zoom,p.weight)
    this.apply()
  }
  private apply(){
    this.revision++
    const c=this.camera,w=this.width,h=this.height
    const width = Math.max(200,Math.min(this.cx,w-this.cx)*2-32)
    const height = Math.max(180,Math.min(this.cy,h-this.cy)*2-154)
    const scale=this.scale=Math.min(width/this.box[0],height/this.box[1])*this.factor
    c.left=-this.cx/scale; c.right=(w-this.cx)/scale
    c.top=this.cy/scale; c.bottom=(this.cy-h)/scale
    const r=new THREE.Euler(this.tilt,0,this.yaw,'ZXY')
    c.position.copy(vec(0,0,7000).applyEuler(r)).add(this.center)
    c.rotation.copy(r)
    c.updateProjectionMatrix()
    c.updateMatrixWorld()
  }
}

export class Display {
  readonly group = new THREE.Group()
  readonly guides = new THREE.Group()
  readonly layer = new THREE.Group()
  readonly selection = new THREE.Group()
  readonly front = new THREE.Group()
  private material:THREE.ShaderMaterial
  private chart:THREE.Points
  private ends:Uint32Array
  private light:ReturnType<typeof pulse>
  private sparks:THREE.Points[]=[]
  private links:THREE.Curve<THREE.Vector3>[]=[]
  private stars:THREE.Points[]=[]
  private reference=''
  private pointer=new THREE.Group()
  private stem:ReturnType<typeof lines>
  constructor(public trace:Trace) {
    this.group.add(this.guides,this.layer,this.selection,this.front,this.pointer)
    this.pointer.visible=false
    this.stem=lines(this.pointer,[origin,vec(0,0,1)],0xffedb6,.65)
    this.stem.frustumCulled=false
    pulse(this.pointer,30,'1,.86,.64',1.4)
    const halo=new THREE.Mesh(new THREE.RingGeometry(16,18,60),new THREE.MeshBasicMaterial({
      color:0xffedbd,side:THREE.DoubleSide,transparent:true,opacity:.93,depthTest:false
    }))
    this.pointer.add(halo)
    const {positions,ends}=lattice(trace)
    this.ends=ends
    const g=new THREE.BufferGeometry()
    g.setAttribute('position',new THREE.BufferAttribute(positions,3))
    this.material=new THREE.ShaderMaterial({
      uniforms:{scale:{value:1}, ratio:{value:1}, progress:{value:0}, source:{value:-1}, solo:{value:false}},
      transparent:true, depthWrite:false, blending:add,
      vertexShader:[
        'uniform float scale,ratio,progress,source; uniform bool solo;',
        'varying vec3 rgb; varying float strength;',
        'void main(){',
        '  float x=position.x, t=position.y;',
        '  bool clock=mod(t+x,2.0)==0.0;',
        '  int age=int(t-source);',
        '  int k=(age+int(x))/2;',
        '  bool chosen=source>=0.0 && age>=0 && abs(x)<=float(age) && mod(float(age)+x,2.0)==0.0 && (k & age)==k;',
        '  float h=clock?0.0:14.0;',
        '  float recent=exp(-0.12*(progress-t));',
        '  vec3 pos=vec3(x*1.1,(640.0-t)*1.55,h);',
        '  gl_Position=projectionMatrix*modelViewMatrix*vec4(pos,1.0);',
        '  gl_PointSize=ratio*clamp(scale*3.3+1.67,1.0,21.0);',
        '  float fleck=fract(sin(dot(position.xy,vec2(12.9898,78.233)))*43758.5453);',
        '  rgb=clock?vec3(1.0,.54,.22):vec3(1.0,.63,.34);',
        '  if(chosen) rgb=vec3(1.0,.92,.64);',
        '  rgb=mix(rgb,vec3(1.0,.98,.8),recent);',
        '  strength=(chosen?.95:(clock?.49:.40))*(.52+fleck*.52+recent*.9);',
        '  strength*=min(1.0,scale*1.82+.2);',
        '  if(solo && !chosen) strength*=.055;',
        '}',
      ].join('\n'),fragmentShader:pointFrag,
    })
    this.chart=new THREE.Points(g,this.material)
    this.chart.frustumCulled=false
    this.layer.add(this.chart)
    const mesh:THREE.Vector3[]=[],edge:THREE.Vector3[]=[],ticks:THREE.Vector3[]=[]
    for(let t=0;t<=LAST;t+=64){
      const x=t+40
      mesh.push(coord(t,-x),coord(t,x))
      ticks.push(coord(t,-x-20),coord(t,-x),coord(t,x),coord(t,x+20))
    }
    for(let i=-1024;i<=1024;i+=128) {
      mesh.push(coord(Math.abs(i),i),coord(LAST,i))
      ticks.push(coord(LAST,i),coord(LAST+12,i))
    }
    edge.push(coord(0),coord(LAST,LAST),coord(0),coord(LAST,-LAST),coord(LAST,-LAST),coord(LAST,LAST))
    lines(this.guides,mesh,ink,.115)
    lines(this.guides,ticks,brass,.54)
    lines(this.guides,edge,brass,.42)
    lines(this.guides,[coord(0),coord(LAST)],brass,.5)
    const scaffold:THREE.Vector3[]=[]
    for(const t of [0,256,512,768,1024]) scaffold.push(coord(t,-t),coord(t,t))
    lines(this.guides,scaffold,gold,.15)
    const clockLine:THREE.Vector3[]=[]
    for(let t=1;t<LAST;t*=2) {
      clockLine.push(vec(-16,(640-t)*B,4),vec(16,(640-t)*B,4))
    }
    lines(this.guides,clockLine,gold,.8)
    this.light=pulse(this.front,70,'1,.66,.23',.62)
    pulse(this.front,16,'1,1,.82',1.8)
    lines(this.front,[vec(-LAST*A,0),vec(LAST*A,0)],gold,.43)
    this.front.add(new THREE.Mesh(new THREE.RingGeometry(16,19,48),new THREE.MeshBasicMaterial({color:0xffefbe,side:THREE.DoubleSide,transparent:true,opacity:.9})))
    // The base ports remain fixed. The front is the actual selected time row.
    for(const [q,c] of trace.writes.entries()) {
      if(!c) continue
      const star=pulse(this.guides,22,'1,.61,.18',1)
      star.position.copy(coord(q,0,16))
      this.stars.push(star)
    }
  }
  private highlight(t:number, originSlot:number, solo:boolean) {
    const hash=t+'/'+originSlot+'/'+solo
    if(hash===this.reference) return
    this.reference=hash
    empty(this.selection)
    this.links=[]; this.sparks=[]
    const sources=this.trace.sources[t]
    this.material.uniforms.source.value=originSlot
    this.material.uniforms.solo.value=solo && originSlot>=0
    for(const source of sources) {
      if(solo && source!==originSlot) continue
      const chosen=source===originSlot, gap=t-source
      for(const sign of [-1,1]) {
        // The height is an annotation. Horizontal coordinates are exact:
        // the first half of a dyadic return travels at speed 1, as does
        // the second half in the opposite direction.
        const path=new THREE.CurvePath<THREE.Vector3>()
        const a=coord(source,0,22), b=coord(source+gap/2,sign*gap/2,22+gap*.85), c=coord(t,0,22)
        path.add(new THREE.LineCurve3(a,b))
        path.add(new THREE.LineCurve3(b,c))
        const road=lines(this.selection,[a,b,b,c],chosen?0xfff7db:0x81cbd8,1)
        road.material.depthTest=false
        const spark=pulse(this.selection,30,'1,.8,.46',1.4)
        this.links.push(path); this.sparks.push(spark)
        for(const p of [a,b]){
          const node=pulse(this.selection,46,'1,.8,.46',1.3)
          node.position.copy(p)
        }
      }
    }
  }
  track(p:ReturnType<typeof trajectory>|undefined, source:number){
    this.pointer.visible=!!p
    if(!p)return
    const z=source===0 ? 0 : 14
    this.pointer.position.copy(coord(p.when,p.x,z))
    this.stem.scale.z=22+1.7*p.x-z
  }
  update(time:number, source:number, solo:boolean, phase:number, scale:number, ratio:number){
    this.chart.geometry.setDrawRange(0,this.ends[time])
    this.front.position.copy(coord(time,0,22))
    this.highlight(time,source,solo)
    for(const s of this.stars) s.visible=s.position.y>=this.front.position.y
    for(let i=0;i<this.links.length;i++) this.sparks[i].position.copy(this.links[i].getPoint(phase))
    this.light.material.uniforms.size.value=(60+6*Math.sin(phase*6.28))*ratio
    const u=this.material.uniforms
    u.progress.value=time
    u.ratio.value=ratio
    u.scale.value=scale
  }
}


export class Grid {
  readonly group = new THREE.Group()
  readonly movie: ReturnType<typeof physical>
  readonly span: number[]
  readonly pitch=84
  readonly lo: Point
  readonly hi: Point
  private center:Point
  private tiles:THREE.InstancedMesh
  private marker = new THREE.Group()
  private ring?:THREE.Mesh
  private sample: Point
  private oldTime=-1
  constructor(host:Host, mode:Experiment) {
    this.movie=physical(host,mode)
    const all=this.movie.frames.flatMap(frame=>[...frame].map(position))
    const xs=all.map(p=>p[0]),ys=all.map(p=>p[1])
    this.lo=[Math.min(...xs)-2, Math.min(...ys)-2]
    this.hi=[Math.max(...xs)+2, Math.max(...ys)+2]
    this.center=[(this.lo[0]+this.hi[0])/2,(this.lo[1]+this.hi[1])/2]
    const w=this.hi[0]-this.lo[0]+1, h=this.hi[1]-this.lo[1]+1
    this.span=[(w+h*.46+2)*this.pitch*.83,(h+w*.54+2)*this.pitch*.83]
    this.sample=this.movie.focus || [0,0]
    const body=new RoundedBoxGeometry(79,79,84,1,5)
    this.tiles=new THREE.InstancedMesh(body,new THREE.MeshStandardMaterial({roughness:.6, metalness:.12}),w*h)
    this.tiles.frustumCulled=false
    this.group.add(this.tiles, this.marker)
    const light=new THREE.DirectionalLight(0xffe7cb,2.1)
    light.position.set(-350,260,970)
    const fill=new THREE.DirectionalLight(0x7f97ce,1.42)
    fill.position.set(540,-430,380)
    this.group.add(light,fill,new THREE.AmbientLight(0xffeed8,.56))
    const marks:THREE.Vector3[]=[]
    for(let x=this.lo[0];x<=this.hi[0];x++) {
      const t=this.at(x,this.lo[1],4)
      marks.push(t.clone().add(vec(0,60)),t.clone().add(vec(0,x%5===0?93:74)))
    }
    for(let y=this.lo[1];y<=this.hi[1];y++) {
      const t=this.at(this.lo[0],y,4)
      marks.push(t.clone().add(vec(-60,0)),t.clone().add(vec(y%5===0?-93:-74,0)))
    }
    lines(this.group,marks,gold,.59)
    const corners: THREE.Vector3[]=[]
    for(const x of [-1,1]) for(const y of [-1,1]) {
      const m=vec(48*x,48*y)
      corners.push(m,vec(48*x,23*y),m,vec(23*x,48*y))
    }
    const label=lines(this.marker,corners,0xfff6dc,1)
    label.material.depthTest=false
    label.renderOrder=5
    const target=this.movie.focus
    if(target){
      const ring=new THREE.Mesh(new THREE.RingGeometry(27,32,48),new THREE.MeshBasicMaterial({
        color:0xff617f,depthTest:false,transparent:true,side:THREE.DoubleSide}))
      ring.position.copy(this.at(target[0],target[1],5))
      ring.renderOrder=6
      this.ring=ring
      this.group.add(ring)
    }
  }
  at(x:number,y:number,z=0) {return vec((x-this.center[0])*this.pitch,(this.center[1]-y)*this.pitch,z)}
  pick(cam:Camera,x:number,y:number){
    const ray=new THREE.Raycaster()
    ray.setFromCamera(new THREE.Vector2(x*2/cam.width-1,1-y*2/cam.height),cam.camera)
    const index=ray.intersectObject(this.tiles,false)[0]?.instanceId
    if(index===undefined)return
    const width=this.hi[0]-this.lo[0]+1
    this.sample=[this.lo[0]+index%width,this.lo[1]+Math.floor(index/width)]
    this.oldTime=-1
  }
  get selected(){return this.sample}
  get cursor(){return this.marker.position}
  bit(t:number, pt=this.sample) {
    return Number(this.movie.frames[t].has(key(...pt))) ^ (t%2)
  }
  update(time:number){
    if(time===this.oldTime) return
    this.oldTime=time
    const color=new THREE.Color(), m=new THREE.Matrix4()
    let n=0
    for(let y=this.lo[1];y<=this.hi[1];y++)for(let x=this.lo[0];x<=this.hi[0];x++){
      const differs=this.movie.frames[time].has(key(x,y))
      const watched=this.movie.focus && this.movie.focus[0]===x && this.movie.focus[1]===y
      const lit=this.bit(time,[x,y])
      const high=differs?.59:0
      color.setHex(differs ? lit ? 0xffb357 : 0x71ceed : (time%2?0x293341:0x18212e))
      if(!differs && x===y && !this.movie.focus) color.multiplyScalar(1.63)
      if(watched && lit) color.setHex(0xff6b79)
      if(watched && this.ring) this.ring.position.z=high*84+5
      m.makeScale(1,1,.22+high)
      m.setPosition(this.at(x,y,(high-.22)*42))
      this.tiles.setMatrixAt(n,m)
      this.tiles.setColorAt(n,color)
      if(x===this.sample[0]&&y===this.sample[1]) this.marker.position.copy(this.at(x,y,high*84+4))
      n++
    }
    this.tiles.instanceMatrix.needsUpdate=true
    this.tiles.computeBoundingSphere()
    this.tiles.instanceColor!.needsUpdate=true
  }
}
