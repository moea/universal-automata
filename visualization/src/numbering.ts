// The papers and UI use Wolfram's order (A New Kind of Science, p. 928).
// The simulations, GPU textures and proof data use Lean's Rule.ofNat order.
// For each Wolfram bit, from least to most significant, give its Lean bit.
export const wolframBits:readonly number[] = [
// B0 S0 B1 B2o S1 S2o B2a B3 B4 S2a S3 S4
    0, 6, 1,  3, 7,  9,  2, 4, 5,  8,10,11
]

const numbers = new Uint16Array(4096), ids = new Uint16Array(4096)
for (let id=0; id<4096; id++) {
  let number=0
  wolframBits.forEach((bit,i)=>number |= ((id>>bit)&1)<<i)
  numbers[id]=number
  ids[number]=id
}
export const toWolfram = (id:number) => numbers[id]
export const fromWolfram = (number:number) => ids[number]

// Original links used ?rule= for Lean IDs. Keep the two keys unambiguous
// even when the same integer is a valid choice under both conventions.
export function readRule(query:URLSearchParams, key:'wolfram'|'host'='wolfram') {
  const legacy=key==='wolfram' && !query.has(key)
  const raw=query.get(legacy?'rule':key)
  if (raw===null || !/^\d{1,4}$/.test(raw) || Number(raw)>=4096) return undefined
  return legacy ? Number(raw) : fromWolfram(Number(raw))
}

export function ruleQuery(id?:number,host?:number) {
  if (id===undefined) return ''
  return '?wolfram='+toWolfram(id)+(host===undefined?'':'&host='+toWolfram(host))
}
