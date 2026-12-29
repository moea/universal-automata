import SerialSlots
import Together

/-! A clock of period twelve requests reads on both data phases and
    both clock phases. The enable mark is consumed at its own slot, so
    the first eligible command is strictly later. -/
namespace Stream15.Serial

structure Timer where
  phase : Fin 12
  enabled : Bool

def Timer.next (t : Timer) (enable : Bool) : Timer :=
  ⟨⟨(t.phase.val+1)%12, Nat.mod_lt _ (by decide)⟩, t.enabled || enable⟩

def Timer.query (t : Timer) :=
  decide (t.phase.val=3 ∨ t.phase.val=4 ∨ t.phase.val=5 ∨ t.phase.val=8)

def Timer.commandOut (t : Timer) (v : Bool) :=
  if t.enabled ∧ (t.phase.val=4 ∨ t.phase.val=8) ∧ v=false
  then some (decide (t.phase.val=8)) else none

def driver (enable : Nat → Bool) : Nat → Timer
  | 0 => ⟨0,false⟩
  | k+1 => (driver enable k).next (enable k)

def command (e : Nat) (v : Nat → Bool) (q : Nat) :=
  if e < q ∧ (q%12=4 ∨ q%12=8) ∧ v q = false then some (decide (q%12=8)) else none

theorem timer_state (e q : Nat) :
    let t := driver (fun k => decide (k=e)) q
    t.phase.val = q%12 ∧ t.enabled = decide (e<q) := by
  induction q with
  | zero => simp [driver]
  | succ q ih =>
    simp only [driver,Timer.next,ih.1,ih.2]
    constructor
    · omega
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega

theorem timer (e : Nat) (v : Nat → Bool) (q : Nat) :
    let t := driver (fun k => decide (k=e)) q
    t.query = CA.Together.query q ∧ t.commandOut (v q) = command e v q := by
  obtain ⟨phase,enabled⟩ := timer_state e q
  simp [Timer.query,Timer.commandOut,CA.Together.query,command,phase,enabled]

#print axioms timer
end Stream15.Serial
