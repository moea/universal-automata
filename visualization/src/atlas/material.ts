// The geometry and its emissive masks use display-space values. The last
// pass adds a low-resolution halo to highlights and very fine film grain.
export const tileVertex=`
in vec3 position;
in vec3 normal;
in vec3 at;
in vec3 shade;
in vec4 info;
uniform mat4 projectionMatrix,modelViewMatrix;
out vec3 vLocal;
flat out vec3 vNormal;
flat out vec3 tint;
flat out vec4 flags;
void main(){
 vLocal=position;vNormal=normal;tint=shade;flags=info;
 vec3 p=position;
 p.xy*=.895;
 p.z=(p.z+.5)*max(.04,info.y);
 gl_Position=projectionMatrix*modelViewMatrix*vec4(p+at,1.);
}`
export const tileFragment=`
precision highp float;
precision highp int;
precision highp usampler2D;
uniform usampler2D field;
uniform int tick;
in vec3 vLocal;
flat in vec3 vNormal;
flat in vec3 tint;
flat in vec4 flags;
out vec4 color;
float pixel(ivec2 q,int n){
 uvec2 packedCell=texelFetch(field,ivec2(n&63,(n&4032)+(q.y&63)),0).rg;
 uint b=q.x<32?packedCell.x:packedCell.y;
 return float((b>>uint(q.x&31))&1u);
}
void main(){
 int n=int(flags.x+.5);
 float loud=flags.z, selected=flags.w;
 if(loud<0.)discard;
 vec2 uv=vLocal.xy+.5;
 vec3 c;
 if(vNormal.z>.9){
  vec2 p=uv*64.;
  ivec2 cell=ivec2(p);
  float footprint=fwidth(p.x)+fwidth(p.y);
  float farAway=smoothstep(1.,14.,footprint);
  float val=pixel(cell,n);
  if(footprint>3.){
    ivec2 offset=ivec2(max(1.,floor(min(footprint*.081,4.))));
    val=(val*2.+pixel((cell+offset)&63,n)+pixel((cell-offset)&63,n)
      +pixel((cell+ivec2(offset.x,-offset.y))&63,n)+pixel((cell+ivec2(-offset.x,offset.y))&63,n))/6.;
  }
  if((n&1)==1 && (tick%2==1||(tick>0&&n>=2048)))val=1.-val;
  vec2 sub=abs(fract(p)-.5);
  float grid=1.-(1.-smoothstep(.22,1.7,footprint))*.69*smoothstep(.38,.49,max(sub.x,sub.y));
  vec2 edge=min(uv,1.-uv);
  float border=1.-smoothstep(.001,.012+.28*max(fwidth(uv.x),fwidth(uv.y)),min(edge.x,edge.y));
  float lit=mix(.047,.24,farAway)+min(flags.y*.034,.19);
  float glow=val*(1.14-farAway*.065)*grid;
  c=tint*(lit+glow+.29*border);
  c+=vec3(.03,.04,.064)+val*val*vec3(.16,.19,.2);
  if(selected>0.)c+=selected*vec3(1.,.71,.29)*(.056+1.45*border);
 }else{
  float y=vLocal.z+.5;
  float facing=vNormal.x>.5?.67:.42;
  float rib=step(.462,max(abs(vLocal.x*vNormal.y),abs(vLocal.y*vNormal.x)));
  c=tint*facing*(.075+.62*y*y+.28*rib+1.23*smoothstep(.893,1.,y));
  c+=vec3(.017,.027,.043)*y;
 }
 color=vec4(c*loud,1.);
}`
export const fullVertex=`
in vec3 position;
out vec2 vUv;
void main(){vUv=position.xy*.5+.5;gl_Position=vec4(position,1.);}
`
export const soften=`
precision highp float;
uniform sampler2D source;
uniform vec2 stepUV;
uniform float threshold;
in vec2 vUv;
out vec4 color;
void main(){
 vec3 v=vec3(0.);
 for(int i=-5;i<=5;i++){
   vec3 t=texture(source,vUv+float(i)*stepUV).rgb;
   float p=max(t.b,max(t.r,t.g));
   float a=exp(-float(i*i)*.123)*.2;
   v+=t*a*mix(1.,smoothstep(.31,.84,p),threshold);
 }
 color=vec4(v,1.);
}`
export const finish=`
precision highp float;
uniform sampler2D source;
uniform sampler2D blurred;
uniform vec2 center;
in vec2 vUv;
out vec4 color;
float hash(vec2 p){vec3 p3=fract(vec3(p.xyx)*.1031);p3+=dot(p3,p3.yzx+33.33);return fract((p3.x+p3.y)*p3.z);}
void main(){
 vec2 d=vUv-center;
 vec3 scene=texture(source,vUv).rgb;
 vec3 halo=texture(blurred,vUv).rgb;
 vec3 air=vec3(.022,.033,.052)+vec3(.027,.060,.090)*exp(-dot(d,d)*7.);
 float stars=step(.9994,hash(floor(gl_FragCoord.xy*.63)))*(.085+.38*hash(gl_FragCoord.xy+5.));
 vec3 col=scene+halo*.71+(air+stars)*clamp(1.-scene.g*3.,0.,1.);
 col*=1.-.48*dot(d,d);
 col+=(hash(gl_FragCoord.xy)-.5)*.013;
 color=vec4(col,1.);
}`
