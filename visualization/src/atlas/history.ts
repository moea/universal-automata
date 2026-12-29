import * as T from 'three'
import {fullVertex} from './material'
import {evolve} from './engine'

// Each texel stores one cell, with birth/death information relative to the
// previous row and a flag for the reference (initially empty) orbit.
export function history(rule:number,seed:Uint8Array){
 let a=seed.slice(),b=new Uint8Array(4096),blank=0
 const grid=new Uint8Array(4096*193)
 for(let t=0;t<=192;t++){
  for(let i=0;i<4096;i++)grid[t*4096+i]=a[i]+2*(b[i]^a[i])+4*(blank^a[i])
  evolve(rule,a,b)
  ;[a,b]=[b,a]
  blank=rule>>(blank?11:0)&1
 }
 return grid
}

const fragmentShader=`
precision highp float;
precision highp int;
precision highp usampler3D;
uniform usampler3D voxels;
uniform vec2 origin;
uniform float unit;
uniform vec2 turn;
uniform int now;
uniform int mask;
uniform float cut;
out vec4 color;
float noise(vec2 p){vec3 q=fract(p.xyx*.1031);q+=dot(q,q.yzx+33.33);return fract((q.x+q.y)*q.z);}
void main(){
 vec2 uv=(gl_FragCoord.xy-origin)/unit;
 float a=turn.x,e=turn.y;
 vec3 right=vec3(cos(a),sin(a),0.);
 vec3 side=vec3(-sin(a),cos(a),0.);
 vec3 up=side*sin(e)+vec3(0.,0.,cos(e));
 vec3 dir=normalize(side*cos(e)-vec3(0.,0.,sin(e))+vec3(.00001));
 // Intersect the orthographic viewing ray with the exact 64-layer window.
 float layers=float(min(now+1,64));
 vec3 halfBox=vec3(32.,32.,layers*.5);
 vec3 eye=right*uv.x+up*uv.y-dir*135.+halfBox;
 vec3 size=halfBox*2.;
 size.y=cut;
 vec3 inv=1./dir;
 vec3 t0=-eye*inv,t1=(size-eye)*inv;
 vec3 lo=min(t0,t1),hi=max(t0,t1);
 float begin=max(lo.x,max(lo.y,lo.z)),end=min(hi.x,min(hi.y,hi.z));
 float rand=noise(gl_FragCoord.xy);
 vec3 sky=vec3(.021,.033,.054)+vec3(.024,.072,.094)*exp(-.00057*dot(uv,uv));
 sky+=.009*(rand-.5)+.19*step(.99923,rand);
 vec3 ground=eye-dir*eye.z/dir.z;
 vec2 g=abs(fract(ground.xy/8.+.5)-.5)*8.;
 float fade=1.-smoothstep(30.,58.,length(ground.xy-32.));
 sky+=vec3(.04,.09,.13)*fade*(1.-smoothstep(.0,1.,min(g.x,g.y)*unit*.45));
 if(begin>end || end<0.){color=vec4(sky,1.);return;}
 // Amanatides-Woo traversal. One sample per intersected voxel.
 vec3 initial=eye+dir*(begin+.0005);
 ivec3 cell=ivec3(floor(initial));
 ivec3 stride=ivec3(sign(dir));
 vec3 distance=(vec3(cell)+step(vec3(0.),dir)-eye)*inv;
 vec3 delta=abs(inv);
 vec3 light=vec3(0.);
 float transmit=1.,cursor=begin;
 int first=max(0,now-63);
 vec3 axis=step(lo.yzx,lo)*step(lo.zxy,lo);
 for(int i=0;i<194;i++){
   if(cursor>=end-.0001||transmit<.009)break;
   float next=min(distance.x,min(distance.y,distance.z));
   uint state=texelFetch(voxels,cell+ivec3(0,0,first),0).r;
   bool lit=(state&uint(mask))!=0u;
   if(lit){
    float z=(float(cell.z)+.5)/layers;
    vec3 cyan=mix(vec3(.16,.3,1.),vec3(.15,1.,.93),smoothstep(.04,.76,z));
    vec3 bright=mix(cyan,vec3(1.55,.76,.27),smoothstep(.77,1.,z));
    if(cell.z==int(layers)-1)bright=vec3(1.7,1.25,.62);
    float len=clamp(next-cursor,0.,1.5);
    float alpha=1.-exp(-len*(.047+.037*z+float(cell.z==int(layers)-1)*.24));
    vec3 local=abs(fract(eye+dir*(cursor+.0002))-.5)*(1.-axis);
    float rim=smoothstep(.37,.48,max(local.x,max(local.y,local.z)));
    float lambert=dot(axis,vec3(.67,.91,1.28));
    light+=bright*(lambert+rim*.45)*alpha*transmit;
    transmit*=1.-alpha;
   }
   axis=step(distance,distance.yzx)*step(distance,distance.zxy);
   cell+=ivec3(axis)*stride;
   distance+=delta*axis;
   cursor=next;
 }
 vec3 back=eye+dir*end;
 vec3 edge=min(initial,size-initial),rear=min(back,size-back);
 float gap=min(max(edge.x,edge.y),min(max(edge.x,edge.z),max(edge.y,edge.z)));
 float other=min(max(rear.x,rear.y),min(max(rear.x,rear.z),max(rear.y,rear.z)));
 float border=1.-smoothstep(.26,1.1,min(gap,other)*unit);
 color=vec4(sky+vec3(.17,.33,.41)*border+(1.-exp(-light*1.48)),1.);
}
`
export class Volume {
 private data=new T.Data3DTexture(new Uint8Array(4096*193),64,64,193)
 private scene=new T.Scene()
 private camera=new T.Camera()
 private uniforms={
  voxels:{value:this.data},origin:{value:new T.Vector2()},unit:{value:1},turn:{value:new T.Vector2()},
  now:{value:0},mask:{value:4},cut:{value:64}
 }
 private material=new T.RawShaderMaterial({glslVersion:T.GLSL3,vertexShader:fullVertex,fragmentShader,uniforms:this.uniforms,depthTest:false,depthWrite:false})
 private plane=new T.Mesh(new T.PlaneGeometry(2,2),this.material)
 yaw=.72;tilt=.5;dx=0;dy=0;zoom=1
 mask=4;cut=64;dirty=true
 constructor(){
  this.data.format=T.RedIntegerFormat;this.data.internalFormat='R8UI'
  this.data.minFilter=this.data.magFilter=T.NearestFilter
  this.plane.frustumCulled=false;this.scene.add(this.plane)
 }
 set(rule:number,seed:Uint8Array){
  ;(this.data.image.data as Uint8Array).set(history(rule,seed))
  this.data.needsUpdate=true;this.dirty=true
 }
 reset(){this.yaw=.72;this.tilt=.5;this.dx=this.dy=0;this.zoom=1;this.dirty=true}
 magnify(f:number){this.zoom=T.MathUtils.clamp(this.zoom*f,.5,14);this.dirty=true}
 draw(r:T.WebGLRenderer,t:number,cx:number,cy:number){
  const u=this.uniforms
  if(t===u.now.value&&!this.dirty)return
  const ratio=r.getPixelRatio(),h=r.domElement.clientHeight
  u.origin.value.set((cx+this.dx)*ratio,(h-cy-this.dy)*ratio)
  u.unit.value=Math.min((2*cx-40)/95,(h-100)/109)*this.zoom*ratio
  u.turn.value.set(this.yaw,this.tilt)
  u.now.value=t;u.mask.value=this.mask;u.cut.value=this.cut
  r.render(this.scene,this.camera);this.dirty=false
 }
 dispose(){this.data.dispose();this.plane.geometry.dispose();this.material.dispose()}
}
