/** Camera choreography over an already recorded time interval. The inspection
 * clock stays on the selected probe. Progress is wall time, not CA time.
 * Equal lengths on the two legs make path progress equal to fractional age.
 */
export const flightDuration=9500
export const stops=[.13,.50,.86,1]

function ease(x:number, start:number, end:number) {
  const a=Math.max(0,Math.min(1,(x-start)/(end-start)))
  return a*a*(3-2*a)
}

export function trajectory(from:number,to:number,progress:number) {
  const gap=to-from
  const phase=(ease(progress,.13,.47)+ease(progress,.53,.86))/2
  const weight=ease(progress,0,.13)*(1-ease(progress,.86,1))
  const at=gap*phase
  const x=Math.min(at,gap-at)
  const slot=Math.round(at)
  // The port samples just before the split. An annotation at the destination
  // represents this read, never a new mark at the centre of the following row.
  return {
    phase,weight,when:from+at,x,slot:from+slot,index:Math.min(slot,gap-slot),
    zoom:Math.min(6.5,2.5+500/gap)+.55*Math.sin(phase*Math.PI),
    tilt:.52+.49*Math.sin(Math.PI*phase),
    yaw:-.66+1.29*ease(progress,.09,.91),
  }
}
