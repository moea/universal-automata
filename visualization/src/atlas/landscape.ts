import * as T from 'three'
import {ungray, exchange,prng} from './engine'
import {proofs,colors,masks,rules} from './catalogue'
import {tileVertex,tileFragment} from './material'
import {Glow} from './pipeline'

export type Layout = 'Matrix'|'Exchange'|'Activity'|'Families'
const v3=(x=0,y=0,z=0)=>new T.Vector3(x,y,z)
const float=(n:number,k:number)=>new T.InstancedBufferAttribute(new Float32Array(n*k),k)
export const pairs=rules.filter(n=>n<=exchange(n))
const heat=['#395a8b','#4272ad','#4e8bd1','#3499d6','#28c3e8','#47e4ed','#8dfdee','#ffd999','#ffb858','#ff893b'].map(col=>new T.Color(col).convertLinearToSRGB())
const high=new T.Color('#ffd092').convertLinearToSRGB()
function grid(){
 const lines:number[]=[]
 for(let j=-48;j<=48;j+=4){
  lines.push(-48,j,-.18,48,j,-.18,j,-48,-.18,j,48,-.18)
 }
 const line=(parts:number[],opacity:number)=>new T.LineSegments(
  new T.BufferGeometry().setAttribute('position',new T.Float32BufferAttribute(parts,3)),
  new T.LineBasicMaterial({color:'#92c3df',transparent:true,opacity,depthWrite:false}))
 const guides=new T.Group()
 guides.add(line(lines,.13))
 const ticks:number[]=[]
 for(let s=0;s<4;s++)for(let j=-32;j<=32;j++){
  const l=j%8?.31:1.2, sign=s%2?-1:1
  if(s<2)ticks.push(j,sign*32.45,0,j,sign*(32.45+l),0)
  else ticks.push(sign*32.45,j,0,sign*(32.45+l),j,0)
 }
 guides.add(line(ticks,.68))
 return guides
}
export class Landscape{
 private scene=new T.Scene()
 private stage=new T.Group()
 private cam=new T.OrthographicCamera(-1,1,1,-1,1,500)
 private geo=new T.InstancedBufferGeometry()
 private at=float(4096,3)
 private tint=float(4096,3)
 private info=float(4096,4)
 private pos=rules.map(()=>v3())
 private prev=rules.map(()=>v3())
 private prior=new Float32Array(4096)
 private heights=new Float32Array(4096)
 private guides=grid()
 private mat=new T.RawShaderMaterial({glslVersion:T.GLSL3,vertexShader:tileVertex,fragmentShader:tileFragment,
   uniforms:{field:{value:null},tick:{value:0}}})
 private glow=new Glow()
 private worldToClip=new T.Matrix4()
 private phase=1
 private metrics:Float32Array
 private rng=prng(192)
 private noise=rules.map(()=>this.rng())
 w=1;h=1;cx=0;cy=0;scale=1;dx=0;dy=0
 angle=-.43;pitch=-.845;zoom=1
 selected=461;hover=-1;filter=0;layout:Layout='Matrix';flat=false
 dirty=true
 constructor(private renderer:T.WebGLRenderer,metrics:Float32Array){
  this.metrics=metrics
  const unit=new T.BoxGeometry()
  this.geo.setIndex(unit.getIndex())
  for(const name of ['position','normal'])this.geo.setAttribute(name,unit.getAttribute(name))
  this.geo.setAttribute('at',this.at);this.geo.setAttribute('shade',this.tint);this.geo.setAttribute('info',this.info)
  this.geo.instanceCount=4096
  const shapes=new T.Mesh(this.geo,this.mat);shapes.frustumCulled=false
  this.scene.add(this.stage);this.stage.add(shapes,this.guides)
  this.cam.position.z=140
  this.arrange('Matrix',false)
 }
 private key(n:number){return this.layout==='Exchange'?Math.min(n,exchange(n)):n}
 select(n:number){this.selected=n;this.paint()}
 updateMetrics(m:Float32Array){this.metrics=m;this.arrange(this.layout)}
 paint(){
  for(let n=0;n<4096;n++){
   const selected=this.key(this.selected)===n
   const hover=this.hover===n
   const show=this.key(n)===n, on=masks[n][this.filter]
   const level=this.level(n)
   const tone=heat[Math.min(9,Math.floor(level*10))]
   let c=tone
   if(this.layout==='Families'||this.filter===1){
    c=new T.Color(colors[proofs[n]]).convertLinearToSRGB()
   }
   if(selected)c=high
   if(this.filter>0&&on&&this.filter!==1)c=high
   let light=(.66+this.noise[n]*.4)*(.87+level*.48)
   if(this.layout==='Families')light=proofs[n]?1.64:.53
   if(this.filter>0)light=on?1.85:.135
   if(selected||hover)light=1.23
   this.tint.setXYZ(n,c.r,c.g,c.b)
   this.info.setX(n,n);this.info.setZ(n,show?light:-1);this.info.setW(n,selected?1:hover?.58:0)
  }
  this.tint.needsUpdate=this.info.needsUpdate=true
  this.dirty=true
 }
 private level(n:number){return Math.min(1,Math.pow(this.metrics[n]*2.05,.56))}
 arrange(to:Layout,animate=true){
  const index=rules.slice()
  if(to==='Families'){
   const order=['A','G','F','Cook','']
   index.sort((a,b)=>order.indexOf(proofs[a])-order.indexOf(proofs[b])||this.metrics[b]-this.metrics[a])
  }else if(to==='Activity')index.sort((a,b)=>this.metrics[a]-this.metrics[b])
  const rank=new Uint16Array(4096)
  ;(to==='Exchange'?pairs:index).forEach((n,i)=>rank[n]=i)
  for(let n=0;n<4096;n++){
   this.prev[n].fromBufferAttribute(this.at,n);this.prior[n]=this.info.getY(n)
   const id=rank[n],p=this.pos[n]
   if(to==='Matrix')p.set(ungray(n&63)-31.5,31.5-ungray(n>>6),0)
   else if(to==='Exchange')p.set((rank[Math.min(n,exchange(n))]%52-25.5)*1.22,(19.5-Math.floor(rank[Math.min(n,exchange(n))]/52))*1.22,0)
   else if(to==='Activity'){
    const a=id*2.39996323,r=Math.sqrt(id/4096)*39
    p.set(Math.sin(a)*r,Math.cos(a)*r,0)
   }else p.set((id%64)-31.5,31.5-(id>>6),0)
   const z=this.level(n)
   this.heights[n]=this.flat?.04:.22+z*z*4.6+this.noise[n]*.22
  }
  this.layout=to;this.phase=animate?0:1
  this.mix();this.paint()
 }
 private mix(){
  const alpha=this.phase*this.phase*(3-2*this.phase)
  this.guides.visible=this.layout==='Matrix'||this.layout==='Families'
  for(let n=0;n<4096;n++){
   const a=this.prev[n],b=this.pos[n]
   this.at.setXYZ(n,a.x+alpha*(b.x-a.x),a.y+alpha*(b.y-a.y),a.z+alpha*(b.z-a.z))
   this.info.setY(n,this.prior[n]+alpha*(this.heights[n]-this.prior[n]))
  }
  this.at.needsUpdate=this.info.needsUpdate=true;this.dirty=true
 }
 reset(){
  this.zoom=1;this.dx=this.dy=0;this.angle=this.flat?0:-.43;this.pitch=this.flat?0:-.845
  this.dirty=true
 }
 size(w:number,h:number,cx:number,cy:number){
  this.w=w;this.h=h;this.cx=cx;this.cy=cy+(w<=690?20:5)
  const d=this.renderer.getPixelRatio()
  this.glow.size(Math.floor(w*d),Math.floor(h*d),cx/w,cy/h)
  this.dirty=true
 }
 magnify(f:number,x=this.cx,y=this.cy){
  const old=this.zoom
  this.zoom=T.MathUtils.clamp(old*f,.4,65)
  const a=this.zoom/old
  this.dx+=(x-this.cx-this.dx)*(1-a);this.dy+=(y-this.cy-this.dy)*(1-a)
  this.dirty=true
 }
 locate(n:number,close=false){
  if(close){
   this.zoom=8
   this.flat=true;this.angle=this.pitch=0
   this.arrange(this.layout,false);this.transform()
  }
  const p=this.point(this.key(n))
  this.dx-=(p.x-this.cx-this.dx)*this.zoom/this.lastZoom+this.dx
  this.dy-=(p.y-this.cy-this.dy)*this.zoom/this.lastZoom+this.dy
  this.dirty=true
 }
 private lastZoom=1
 private transform(){
  const {w,h,cam,cx,cy}=this
  const baseline=Math.min((cx*2-36)/83,(h-(w<690?175:100))/(this.flat?70:64))
  this.scale=Math.max(1,baseline)*this.zoom
  this.lastZoom=this.zoom
  const x=cx+this.dx,y=cy+this.dy
  cam.left=-x/this.scale;cam.right=(w-x)/this.scale;cam.top=y/this.scale;cam.bottom=(y-h)/this.scale
  cam.updateProjectionMatrix();cam.updateMatrixWorld()
  this.stage.rotation.set(this.pitch,0,this.angle)
  this.stage.updateMatrixWorld()
  this.worldToClip.copy(cam.projectionMatrix).multiply(cam.matrixWorldInverse).multiply(this.stage.matrixWorld)
 }
 point(n:number,v=v3()){
  v.fromBufferAttribute(this.at,n);v.z+=this.info.getY(n)
  v.applyMatrix4(this.worldToClip)
  v.x=(v.x+1)*.5*this.w;v.y=(1-v.y)*.5*this.h
  return v
 }
 pick(x:number,y:number){
  const v=v3(),a=Math.cos(this.angle),b=Math.sin(this.angle),p=Math.cos(this.pitch)
  let hit=-1,depth=1e5, score=Infinity
  for(let n=0;n<4096;n++){
   if(this.info.getZ(n)<0)continue
   this.point(n,v)
   const u=(x-v.x)/this.scale,t=(v.y-y)/this.scale
   const f=Math.max(Math.abs(u*a+t*b/p),Math.abs(t*a/p-u*b))
   if(f<.49&&v.z<depth){hit=n;depth=v.z;score=0}
   else if(score>0){
    const d=u*u+t*t
    if(d<score&&d<Math.max(.68,(6/this.scale)**2)){score=d;hit=n}
   }
  }
  return hit
 }
 draw(dt:number,texture:T.Texture,tick:number){
  if(this.phase<1){this.phase=Math.min(1,this.phase+dt*1.35);this.mix()}
  const u=this.mat.uniforms
  if(!this.dirty&&u.tick.value===tick&&u.field.value===texture)return false
  this.transform()
  u.field.value=texture;u.tick.value=tick
  this.glow.render(this.renderer,this.scene,this.cam)
  this.dirty=false;return true
 }
 dispose(){
  this.glow.dispose();this.geo.dispose();this.mat.dispose()
  this.stage.traverse(o=>{if(o instanceof T.LineSegments){o.geometry.dispose();o.material.dispose()}})
 }
}
