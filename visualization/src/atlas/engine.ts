// Coordinates and transition order follow CA.Rule in lean/Universal/Rules.lean.
export const cls = ['0','1','2a','2o','3','4']
export function exchange(rule:number) {
  let out=0
  const flip=[5,4,2,3,1,0]
  for(let i=0;i<12;i++)out|=(1-(rule>>((i<6?6:0)+flip[i%6])&1))<<i
  return out
}
export const gray=(x:number)=>x^(x>>1)
export function ungray(x:number){let n=x;while(x>>=1)n^=x;return n}
export function transition(n:number,x:number,u:number,r:number,d:number,l:number){
  const count=u+r+d+l
  return (n>>(6*x+count+Number(count>2||count===2&&u===d)))&1
}
export function notation(n:number){
  const side=(a:number)=>cls.filter((_,k)=>n>>a+k&1).join('')||'–'
  return 'B'+side(0)+'/S'+side(6)
}
export function bounded(n:number){
 const b=n&1,s=n>>11&1
 const box=((n>>1&1)===b||b+s===2)&&((n>>10&1)===s||!b&&!s)
 const diamond=(r:number)=>(r&3351)===1&&(!(r&32)||!(r&192))
 return box||diamond(n)||diamond(exchange(n))
}
export function prng(seed:number){
  return ()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/4294967296}
}
export const seeds=['Crystal','Glider','Cross','Single cell','Noise','Sparse'] as const
export function pattern(seed:number,size=64,variant=1236){
 const rng=prng(variant), out=new Uint8Array(size*size)
 for(let y=0;y<size;y++)for(let x=0;x<size;x++){
  const i=x-size/2,j=y-size/2,a=Math.abs(i),b=Math.abs(j),r=a+b
  const alive=[
   r===4 || (a===1&&b===1) || (a*b===0&&r===8) || (a===b&&r===12),
   j===-1&&i===0||i===1&&j===0||j===1&&a<=1,
   (a===0||b===0)&&r<=6, r===0, rng()<.37,rng()<.038
  ][seed]
  out[y*size+x]=+alive
 }
 return out
}
export function evolve(n:number, a:Uint8Array,b:Uint8Array,side=64){
 for(let y=0;y<side;y++){
  const here=y*side,up=(y+side-1)%side*side,down=(y+1)%side*side
  for(let x=0;x<side;x++) b[here+x]=transition(n,a[here+x],a[up+x],a[here+(x+1)%side],a[down+x],a[here+(x+side-1)%side])
 }
}
export function pack(a:Uint8Array){
 const words=new Uint32Array(128)
 for(let i=0;i<4096;i++) words[i>>>5]|=a[i]<<(i&31)
 return words
}

// Independent 32-bit CPU path for measuring the response of every rule.
// Roughness counts the fraction of disagreeing east and south neighbours.
function count(x:number){
 x-=x>>>1&0x55555555
 x=(x&0x33333333)+(x>>>2&0x33333333)
 return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24
}
export function wordStep(n:number,a:Uint32Array,b:Uint32Array){
 let edges=0
 for(let i=0;i<128;i++){
  const m=a[i],j=a[i^1],u=a[(i+126)&127],d=a[(i+2)&127]
  const l=m<<1|j>>>31,r=m>>>1|j<<31
  const h0=~(l|r),h1=l^r,h2=l&r,v0=~(u|d),v1=u^d,v2=u&d
  const f0=h0&v0,f1=h0&v1|h1&v0,f2=h1&v1,f3=h2&v0|h0&v2,f4=h2&v1|h1&v2,f5=h2&v2
  const birth=(-(n&1)&f0)|(-(n>>1&1)&f1)|(-(n>>2&1)&f2)|(-(n>>3&1)&f3)|(-(n>>4&1)&f4)|(-(n>>5&1)&f5)
  const live=(-(n>>6&1)&f0)|(-(n>>7&1)&f1)|(-(n>>8&1)&f2)|(-(n>>9&1)&f3)|(-(n>>10&1)&f4)|(-(n>>11&1)&f5)
  b[i]=m&live|~m&birth
  edges+=count(m^r)+count(m^d)
 }
 return edges/8192
}
export function metrics(initial:Uint8Array){
 const seed=pack(initial), result=new Float32Array(4096)
 let a=new Uint32Array(128),b=new Uint32Array(128)
 for(let n=0;n<4096;n++){
  a.set(seed)
  for(let k=0;k<18;k++){
   const rough=wordStep(n,a,b)
   if(k>=12)result[n]+=rough/6
   const c=a;a=b;b=c
  }
 }
 return result
}
