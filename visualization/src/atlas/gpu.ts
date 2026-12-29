import * as T from 'three'
import {pack} from './engine'

// One texel holds a complete row in two unsigned 32-bit words. The fragment
// program evolves 64 sites at a time, using masks for the six rotation classes.
const vertexShader=`
in vec3 position;
void main(){gl_Position=vec4(position,1.);}
`
const fragmentShader=`
precision highp float;
precision highp int;
precision highp usampler2D;
uniform usampler2D field;
layout(location=0) out uvec2 result;
uvec2 cell(int i,int y){return texelFetch(field,ivec2(i,y),0).rg;}
uint flag(int rule,int k){return 0u-uint((rule>>k)&1);}
void main(){
 ivec2 p=ivec2(gl_FragCoord.xy);
 int n=p.x+(p.y>>6)*64, start=p.y&(~63);
 uvec2 a=cell(p.x,p.y);
 uvec2 u=cell(p.x,start+((p.y+63)&63));
 uvec2 d=cell(p.x,start+((p.y+1)&63));
 uvec2 l=(a<<1u)|(a.yx>>31u), r=(a>>1u)|(a.yx<<31u);
 uvec2 h0=~(l|r),h1=l^r,h2=l&r;
 uvec2 v0=~(u|d),v1=u^d,v2=u&d;
 uvec2 c[6]=uvec2[6](h0&v0,(h0&v1)|(h1&v0),h1&v1,(h2&v0)|(v2&h0),(h2&v1)|(v2&h1),h2&v2);
 result=uvec2(0u);
 for(int k=0;k<6;k++) result|=c[k]&((~a&flag(n,k))|(a&flag(n,k+6)));
}`
export class Bank{
 private scene=new T.Scene()
 private cam=new T.Camera()
 private quad=new T.Mesh(new T.PlaneGeometry(2,2),new T.RawShaderMaterial({
  vertexShader,fragmentShader,glslVersion:T.GLSL3,depthTest:false,depthWrite:false,uniforms:{field:{value:null}}
 }))
 private seed=new T.DataTexture(new Uint32Array(128*4096),64,4096,T.RGIntegerFormat,T.UnsignedIntType)
 private targets=[0,1].map(()=>new T.WebGLRenderTarget(64,4096,{
   format:T.RGIntegerFormat,type:T.UnsignedIntType,internalFormat:'RG32UI',depthBuffer:false,
   minFilter:T.NearestFilter,magFilter:T.NearestFilter,generateMipmaps:false
 }))
 // Keep every 24th frame on the GPU for repeat scrubs. Each is 2 MiB.
 // Targets are reused when drawing another seed, with a fresh validity range.
 private checkpoints=new Map<number,T.WebGLRenderTarget>()
 private validTo=0
 private target(t:number) {
  if(t%24!==0)return this.targets[(t-1)%2]
  if(!this.checkpoints.has(t))this.checkpoints.set(t,this.targets[0].clone())
  return this.checkpoints.get(t)!
 }
 tick=0
 constructor(private renderer:T.WebGLRenderer,pattern:Uint8Array){
  this.seed.internalFormat='RG32UI'
  this.quad.frustumCulled=false;this.scene.add(this.quad)
  this.reset(pattern)
 }
 reset(pattern:Uint8Array){
  const row=pack(pattern)
  const data=this.seed.image.data as unknown as Uint32Array
  for(let i=0;i<4096;i++)for(let j=0;j<64;j++){
    const idx=((i>>6)*4096+j*64+(i&63))*2
    data[idx]=row[2*j];data[idx+1]=row[2*j+1]
  }
  this.seed.needsUpdate=true;this.tick=this.validTo=0
 }
 get texture(){return this.tick===0?this.seed:this.target(this.tick).texture}
 seek(t:number,limit=24){
  const start=24*Math.floor(Math.min(t,this.validTo)/24)
  if(t<this.tick||this.tick<start)this.tick=start
  if(this.tick===t)return
  const r=this.renderer, old=r.autoClear
  r.autoClear=false
  for(let j=0;this.tick<t&&j<limit;j++){
    this.quad.material.uniforms.field.value=this.texture
    r.setRenderTarget(this.target(this.tick+1))
    r.render(this.scene,this.cam)
    this.tick++
  }
  this.validTo=Math.max(this.validTo,this.tick)
  r.setRenderTarget(null);r.autoClear=old
 }
 dispose(){
  this.targets.forEach(rt=>rt.dispose());this.seed.dispose()
  this.checkpoints.forEach(rt=>rt.dispose())
  this.quad.geometry.dispose();this.quad.material.dispose()
 }
}
