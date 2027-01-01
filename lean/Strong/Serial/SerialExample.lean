import SerialObserve

/-! Reproduce the width, initial period, variable site counts and a
    distinguishing site of the two one-state inputs in Appendix C.2 of the supplement. -/
namespace CA.SerialLine.Planar.Example
open Gate Gate.Node Gate.Node.System Rule54Lean Tag SourceMachine

def search : Machine (Fin 1) := fun q b =>
  if b then none else some ⟨false,.right,q⟩

def initial (b : Bool) : Fin 1 × Tape := (0,⟨[],b,[]⟩)

def sample (b : Bool) :=
  let w := word search (initial b)
  (w.x.row.length, 2^w.m, (SerialLoader.packets (translate 1) w).length)

def difference :=
  let a := word search (initial true)
  let b := word search (initial false)
  let pairs := (Stream15.Serial.encode a.x.row).zip (Stream15.Serial.encode b.x.row)
  (pairs.zipIdx.find? fun e => e.1.1 != e.1.2).map fun e =>
    let s := SerialLoader.dataSlot a.m e.2
    let p := (SerialLoader.packetAt (translate 1) s).headD (0,0)
    let t := (p.1 - observeOrigin.1 - AnyTick.aim.1,p.2 - observeOrigin.2 - AnyTick.aim.2)
    let test := fun bit => cell search (initial bit) p.1 p.2
    let patched := fun bit => cellAtAnyTick search (initial bit) t.1 t.2
    (e.2,s.2,p,t,test true,test false,patched true,patched false)

#eval [sample true,sample false]
#eval difference
end CA.SerialLine.Planar.Example
