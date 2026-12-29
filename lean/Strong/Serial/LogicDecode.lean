import LogicRaw
import LogicState

namespace CA.SerialLine.Logic
open Rule54Lean Tag SourceMachine
open Stream15.Serial (Timer)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def ring (p : Fin 12) (i : Nat) := decide (i < p.val ∧ p.val ≤ i+6)

def packed (a : Chip) : Bits where
  p0 := ring a.timer.phase 0
  p1 := ring a.timer.phase 1
  p2 := ring a.timer.phase 2
  p3 := ring a.timer.phase 3
  p4 := ring a.timer.phase 4
  p5 := ring a.timer.phase 5
  armed := a.timer.enabled
  stopped := a.data.stopped
  scan := a.data.scan
  q0 := a.data.q.val.testBit 0
  q1 := a.data.q.val.testBit 1
  q2 := a.data.q.val.testBit 2
  q3 := a.data.q.val.testBit 3
  move := decide (a.data.d=.right)
  short := a.short
  skip := a.skip
  seek := a.data.seek
  run := a.data.run
  tail := a.data.tail
  pad := a.data.pad
  left := a.data.left
  right := a.data.right
  valid := a.data.valid
  payload := a.data.payload
  emit := a.data.emit
  outL := a.data.outL
  outR := a.data.outR
  carry := a.data.carry
  saved := a.data.saved
  pipe0 := a.pipe 0
  pipe1 := a.pipe 1
  pipe2 := a.pipe 2
  pipe3 := a.pipe 3
  pipe4 := a.pipe 4

def bus (a : Chip) (e l v : Bool) : Bus := ⟨packed a,e,l,v⟩

theorem ring_ok (a : Chip) (e l v : Bool) :
    let b := bus a e l v
    let t := a.timer.next e
    v0 b = ring t.phase 0 ∧
    b.r.p0 = ring t.phase 1 ∧ b.r.p1 = ring t.phase 2 ∧
    b.r.p2 = ring t.phase 3 ∧ b.r.p3 = ring t.phase 4 ∧ b.r.p4 = ring t.phase 5 ∧
    v1 b = decide (a.timer.phase.val=3) ∧ v2 b = decide (a.timer.phase.val=4) ∧
    v3 b = decide (a.timer.phase.val=5) ∧ v5 b = decide (a.timer.phase.val=8) ∧
    v6 b = decide (a.timer.phase.val=10) ∧ v10 b = t.query := by
  have ok : ∀ p : Fin 12,
      let c : Chip := { timer := ⟨p,false⟩ }
      let b := bus c false false false
      let t := c.timer.next false
      v0 b = ring t.phase 0 ∧
      b.r.p0 = ring t.phase 1 ∧ b.r.p1 = ring t.phase 2 ∧
      b.r.p2 = ring t.phase 3 ∧ b.r.p3 = ring t.phase 4 ∧ b.r.p4 = ring t.phase 5 ∧
      v1 b = decide (p.val=3) ∧ v2 b = decide (p.val=4) ∧
      v3 b = decide (p.val=5) ∧ v5 b = decide (p.val=8) ∧
      v6 b = decide (p.val=10) ∧ v10 b = t.query := by decide +kernel
  exact ok a.timer.phase

def rom (a : Chip) (f : Move State → Bool) :=
  ((u15 a.data.q a.data.scan).map f).getD false

theorem rom_ok (a : Chip) (e l v : Bool) :
    let b := bus a e l v
    (v45 b && b.r.scan) = (u15 a.data.q a.data.scan).isNone ∧
    v75 b = rom a (fun z => z.next.val.testBit 0) ∧
    v99 b = rom a (fun z => z.next.val.testBit 1) ∧
    v116 b = rom a (fun z => z.next.val.testBit 2) ∧
    v131 b = rom a (fun z => z.next.val.testBit 3) ∧
    v148 b = rom a (fun z => decide (z.dir=.right)) ∧ v270 b = rom a (·.write) := by
  have ok : ∀ (q : State) (x : Bool),
      let t : Chip := {data := {q,scan := x}}
      let b := bus t false false false
      (v45 b && b.r.scan) = (u15 q x).isNone ∧
      v75 b = rom t (fun z => z.next.val.testBit 0) ∧
      v99 b = rom t (fun z => z.next.val.testBit 1) ∧
      v116 b = rom t (fun z => z.next.val.testBit 2) ∧
      v131 b = rom t (fun z => z.next.val.testBit 3) ∧
      v148 b = rom t (fun z => decide (z.dir=.right)) ∧ v270 b = rom t (·.write) := by decide +kernel
  exact ok a.data.q a.data.scan

theorem edges (a : Chip) (e l v : Bool) :
    let b := bus a e l v
    let cmd := a.timer.commandOut v
    v54 b = a.halt v ∧
    v58 b = (cmd.isSome && !a.data.stopped && (u15 a.data.q a.data.scan).isSome) ∧
    v165 b = a.listen ∧ v355 b = (l || a.ahead) := by
  obtain ⟨_,_,_,_,_,_,p3,_,p5,p8,p10,_⟩ := ring_ok a e l v
  have fail := (rom_ok a e l v).1
  have edge : v19 (bus a e l v) =
      ((a.timer.commandOut v).isSome && !a.data.stopped) := by
    have valid : ∀ (p : Fin 12) (en w s : Bool),
        let t : Chip := {timer:=⟨p,en⟩,data:={stopped:=s}}
        v19 (bus t false false w) = ((t.timer.commandOut w).isSome && !s) := by decide +kernel
    exact valid a.timer.phase a.timer.enabled v a.data.stopped
  have alarm : v54 (bus a e l v) = a.halt v := by
    rw [Chip.halt,← fail,← edge,v54,v53,v52,v51]
    unfold andNot
    grind only
  refine ⟨alarm,?_,?_,?_⟩
  · simp only [v58,andNot,alarm,edge,Chip.halt]
    cases u15 a.data.q a.data.scan <;> simp <;> grind only
  · simp only [v165,v164,v163,v162,v161,v160,v159,p3,p5,andNot,Chip.listen]
    simp only [bus,packed]
    grind only
  · simp only [v355,v354,v353,v352,v350,v349,v348,v347,v159,p8,p10,andNot,Chip.ahead]
    simp only [bus,packed]
    generalize a.pipe 4 = bit
    grind only

end CA.SerialLine.Logic
