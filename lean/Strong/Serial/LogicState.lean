import SerialFeedback

/-! Register semantics of the serial board. The phase ring, data latch
    and five-bit write delay have no unbounded counters. -/
namespace CA.SerialLine.Logic
open Rule54Lean Tag SourceMachine Stream15.Serial

structure Data where
  q : State := 0
  d : Dir := .left
  stopped : Bool := false
  scan : Bool := false
  seek : Bool := false
  run : Bool := false
  tail : Bool := false
  pad : Bool := false
  left : Bool := false
  right : Bool := false
  valid : Bool := false
  payload : Bool := false
  emit : Bool := false
  outL : Bool := false
  outR : Bool := false
  carry : Bool := false
  saved : Bool := false

namespace Data

def sent (a : Data) :=
  (a.emit && !a.left && !a.right) || (a.left && a.outL) || (a.right && a.outR)

def sample (a : Data) (b : Bool) : Data :=
  let capture := !a.left && !a.right && ((b && a.seek) || a.run || a.emit)
  let near := if a.d = .right then b else a.payload
  let far := if a.d = .right then a.payload else b
  let put := a.carry && (a.run || a.tail)
  let take := near && a.run && a.valid
  {a with
    left := capture
    right := a.left
    valid := if capture then b else a.valid
    payload := if a.left then b else a.payload
    scan := if a.right && a.seek then near else a.scan
    seek := a.seek && !a.right
    run := if a.right then a.seek || (a.run && a.valid) else a.run
    tail := if a.right then a.run && !a.valid else a.tail
    pad := if a.right then a.tail else a.pad
    saved := if a.right then far else a.saved
    carry := if a.right && a.run then a.saved else a.carry
    emit := if a.right then a.run || a.tail || a.pad else a.emit
    outL := if a.right then (if a.d = .right then put else take) else a.outL
    outR := if a.right then (if a.d = .right then take else put) else a.outR}

def launch (a : Data) : Data :=
  if a.stopped then a else
    match u15 a.q a.scan with
    | none => {a with stopped := true}
    | some z => {a with q := z.next, d := z.dir, carry := z.write, seek := true}

end Data

structure Chip where
  timer : Timer := ⟨0,false⟩
  data : Data := {}
  short : Bool := false
  skip : Bool := false
  pipe : Fin 5 → Bool := fun _ => false

namespace Chip

def listen (a : Chip) :=
  !a.skip && (if a.short then decide (a.timer.phase.val=3) else decide (a.timer.phase.val=5))

def ahead (a : Chip) :=
  a.pipe 4 && (if a.short then decide (a.timer.phase.val=8) else decide (a.timer.phase.val=10))

def halt (a : Chip) (v : Bool) :=
  (a.timer.commandOut v).isSome && !a.data.stopped && (u15 a.data.q a.data.scan).isNone

def pipeNext (p : Fin 5 → Bool) (b : Bool) (i : Fin 5) : Bool :=
  if i.val=0 then b else p ⟨i.val-1,by omega⟩

def work (a : Chip) (cmd : Option Bool) (b : Bool) : Chip :=
  match cmd with
  | some short =>
    let go := !a.data.stopped && (u15 a.data.q a.data.scan).isSome
    {a with data := a.data.launch, short := if go then short else a.short, skip := go}
  | none =>
    {a with
      data := if a.listen then a.data.sample b else a.data
      skip := false
      pipe := if a.listen then pipeNext a.pipe a.data.sent else a.pipe}

def next (a : Chip) (enable v : Bool) : Chip :=
  {a.work (a.timer.commandOut v) (!v) with timer := a.timer.next enable}

end Chip
end CA.SerialLine.Logic
