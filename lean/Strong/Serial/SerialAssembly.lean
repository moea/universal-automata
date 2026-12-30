import GateRealize
import RouteAudit
import SerialStart

/-! Assemble the one-line drawing. The only remaining hypotheses at
    this intermediate step are Boolean signal identities, explicitly
    separated from the proofs about planar motion and startup. -/
namespace CA.SerialLine.Planar
open Gate Gate.Node Gate.Node.System Fabric Fabric.Path
open Rule54Lean Tag SourceMachine

theorem world (a : Row.Run) (d : Echo.Port.Cross.Layout.Traffic)
    (w : Fin 2 → Loader.Train) (h : Alignment a.s d w) : Autonomous a d w :=
  realize a d w h (separated a.s)

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def PinsOK : Prop :=
  let m := delay M z
  let x := Stream15.input M z
  let s := (row M z).s
  ∀ q, s 29 q = decide (q = enable m) ∧ s 30 q = inputWrites m x (q+1) ∧
    s 31 q = Echo.Port.reply (writes m x) Together.query q ∧
    s 42 q = Together.query (q+1) ∧ s 85 q = signal hostRule m x q ∧
    s 345 q = writes m x (q+1)

theorem installed (h : PinsOK M z) :
    Autonomous (row M z) (memory M z) (word M z).train :=
  world _ _ _ (SerialLoader.alignment _ _ _ (funext fun q => (h q).1)
    (funext fun q => (h q).2.1) (funext fun q => (h q).2.2.1)
    (funext fun q => (h q).2.2.2.1) (funext fun q => (h q).2.2.2.2.2))

theorem reduction (h : PinsOK M z) :
    (∃ n, StopsIn (U15Universal.sourceStep M) n z) ↔
    ∃ t, run hostRule (2*t) (plane M z) 0 0 = true := by
  rw [←starts, (installed M z h).2.2,alarm_iff]
  apply exists_congr
  intro q
  change _ ↔ (row M z).s 85 q = true
  rw [(h q).2.2.2.2.1]

#print axioms world
#print axioms installed
#print axioms reduction
end CA.SerialLine.Planar
