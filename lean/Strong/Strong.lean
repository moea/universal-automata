import Strong.Nine453
import Strong.Nine461
import Strong.Serial453
import Strong.Serial461
import InstanceBinary

/-! # Finite starts for both hosts and both memory layouts

`CA.Strong.correct layout host M z` gives both observation schedules and
their colour exchanges on a single list of sites. Time zero is included.
The first hit, when there is one, occurs at an even time. -/
namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate

inductive Layout where
  | nine
  | serial

inductive Host where
  | r453
  | r461

def Host.number : Host → Nat
  | .r453 => 453
  | .r461 => 461

def Host.exchange : Host → Nat
  | .r453 => 1739
  | .r461 => 1227

variable {N : Nat}

/-- The list for a given machine and input depends on the host and layout,
but neither the sampling schedule nor the polarity of the observer. -/
noncomputable def sites (layout : Layout) (host : Host) (M : Machine (Fin N)) (z : Fin N × Tape) :
    Sites :=
  match layout, host with
  | .nine,   .r453 => _root_.Strong.Nine453.CA.AnyTick.sites M z
  | .nine,   .r461 => _root_.Strong.Nine461.CA.AnyTick.sites M z
  | .serial, .r453 => _root_.Strong.Serial453.CA.SerialLine.Planar.anySites M z
  | .serial, .r461 => _root_.Strong.Serial461.CA.SerialLine.Planar.anySites M z

/-- Finite-start Theorem 1.2 and its even-sampling consequence on the same list. -/
structure Reduction (r d : Nat) (s : Sites) (halts : Prop) : Prop where
  even : halts ↔ ∃ t, run r (2*t) (draw s) 0 0 = true
  anyTick : halts ↔ ∃ t, run r t (draw s) 0 0 = true
  evenDual : halts ↔ ∃ t, run d (2*t) (neg (draw s)) 0 0 = false
  anyTickDual : halts ↔ ∃ t, run d t (neg (draw s)) 0 0 = false
  firstEven : halts ↔ ∃ t, run r (2*t) (draw s) 0 0 = true ∧
    ∀ j, j < 2*t → run r j (draw s) 0 0 = false

theorem correct (layout : Layout) (host : Host) (M : Machine (Fin N)) (z : Fin N × Tape) :
    Reduction host.number host.exchange (sites layout host M z)
      (∃ k, StopsIn (U15Universal.sourceStep M) k z) := by
  cases layout <;> cases host
  · exact ⟨_root_.Strong.Nine453.CA.Strong.rule453 M z,
           _root_.Strong.Nine453.CA.Strong.anyTick453 M z,
           _root_.Strong.Nine453.CA.Strong.rule1739 M z,
           _root_.Strong.Nine453.CA.Strong.anyTick1739 M z,
           _root_.Strong.Nine453.CA.AnyTick.first_even M z⟩
  · exact ⟨_root_.Strong.Nine461.CA.Strong.rule461 M z,
           _root_.Strong.Nine461.CA.Strong.anyTick461 M z,
           _root_.Strong.Nine461.CA.Strong.rule1227 M z,
           _root_.Strong.Nine461.CA.Strong.anyTick1227 M z,
           _root_.Strong.Nine461.CA.AnyTick.first_even M z⟩
  · exact ⟨_root_.Strong.Serial453.CA.SerialLine.rule453 M z,
           _root_.Strong.Serial453.CA.SerialLine.anyTick453 M z,
           _root_.Strong.Serial453.CA.SerialLine.rule1739 M z,
           _root_.Strong.Serial453.CA.SerialLine.anyTick1739 M z,
           _root_.Strong.Serial453.CA.SerialLine.Planar.first_even M z⟩
  · exact ⟨_root_.Strong.Serial461.CA.SerialLine.rule461 M z,
           _root_.Strong.Serial461.CA.SerialLine.anyTick461 M z,
           _root_.Strong.Serial461.CA.SerialLine.rule1227 M z,
           _root_.Strong.Serial461.CA.SerialLine.anyTick1227 M z,
           _root_.Strong.Serial461.CA.SerialLine.Planar.first_even M z⟩

open Weak.InstanceBinary (Bits haltingCode read_halts)

/-- The same construction on arbitrary strings in the binary format used in
the pattern occurrence paper (Appendix B). A malformed string selects a nonhalting source machine. -/
noncomputable def binarySites (layout : Layout) (host : Host) (bits : Bits) : Sites :=
  let z := Weak.InstanceBinary.read bits
  sites layout host z.machine (z.state,z.tape)

theorem binary (layout : Layout) (host : Host) (bits : Bits) :
    Reduction host.number host.exchange (binarySites layout host bits) (haltingCode bits) := by
  rw [← read_halts]
  let z := Weak.InstanceBinary.read bits
  exact correct layout host z.machine (z.state,z.tape)

/-- A horizontal pattern, at any translate. No condition is imposed
on the intervening cells. Both coordinates range over all integers. -/
def MarkerHit (r : Nat) (L : Int) (b : Bool) (c : Scene) (t : Nat) : Prop :=
  ∃ x y : Int, run r t c x y = b ∧ run r t c (x+L) y = (!b) ∧
    run r t c (x+2*L) y = (!b) ∧ run r t c (x+3*L) y = b

/-- On marked serial starts unrestricted occurrence and the watched
origin have the same first hit. The dual has the opposite colours. -/
structure MarkerReduction (h : Host) (L : Int) (s : Sites) (halts : Prop) : Prop where
  base : halts ↔ ∃ t, MarkerHit h.number L true (draw s) t
  dual : halts ↔ ∃ t, MarkerHit h.exchange L false (neg (draw s)) t
  zero : ¬ MarkerHit h.number L true (draw s) 0
  zeroDual : ¬ MarkerHit h.exchange L false (neg (draw s)) 0
  origin : halts ↔ ∃ t, run h.number t (draw s) 0 0 = true
  first : halts → ∃ t, MarkerHit h.number L true (draw s) (2*t) ∧
    run h.number (2*t) (draw s) 0 0 = true ∧
    ∀ j, j < 2*t → ¬ MarkerHit h.number L true (draw s) j ∧
      run h.number j (draw s) 0 0 = false

theorem Host.exchange_rule (h : Host) : Rule.ofNat h.exchange = (Rule.ofNat h.number).exch := by
  refine congr (congrArg Rule.mk (funext ?_)) (funext ?_) <;> cases h <;> decide +kernel

theorem marker_exchange (h : Host) (L : Int) (c : Scene) (t : Nat) :
    MarkerHit h.exchange L false (neg c) t ↔ MarkerHit h.number L true c t := by
  simp only [MarkerHit, run, h.exchange_rule, Rule.iter_exch, neg, Bool.not_false, Bool.not_true,
    Bool.not_eq_false', Bool.not_eq_true']

private theorem withExchange {h : Host} {L : Int} {s : Sites} {halts : Prop}
    (p : let hit := MarkerHit h.number L true (draw s)
         (halts ↔ ∃ t, hit t) ∧ ¬ hit 0 ∧ (halts ↔ ∃ t, run h.number t (draw s) 0 0 = true) ∧
         (halts → ∃ t, hit (2*t) ∧ run h.number (2*t) (draw s) 0 0 = true ∧
           ∀ j, j < 2*t → ¬ hit j ∧ run h.number j (draw s) 0 0 = false)) :
    MarkerReduction h L s halts :=
  ⟨p.1, p.1.trans (exists_congr fun t => (marker_exchange h L _ t).symm),
   p.2.1, fun hit => p.2.1 ((marker_exchange h L _ 0).mp hit), p.2.2.1, p.2.2.2⟩

/-- A common threshold for both hosts. At every larger odd spacing a
fixed 13-entry prefix suffices for every source machine and tape. -/
theorem marker_large :
    ∃ D : Int, ∀ L : Int, D < L → L % 2 = 1 → ∀ h : Host, ∃ m : Sites, m.length = 13 ∧
    ∀ {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape),
      MarkerReduction h L (m ++ sites .serial h M z) (∃ k, StopsIn (U15Universal.sourceStep M) k z) := by
  obtain ⟨D,a⟩ := _root_.Strong.Serial453.CA.SerialLine.Planar.marker_family
  obtain ⟨E,b⟩ := _root_.Strong.Serial461.CA.SerialLine.Planar.marker_family
  refine ⟨max D E,?_⟩
  intro L gap odd h
  cases h
  · obtain ⟨m,size,works⟩ := a L (by omega) odd
    exact ⟨m,size,fun M z => withExchange (works M z)⟩
  · obtain ⟨m,size,works⟩ := b L (by omega) odd
    exact ⟨m,size,fun M z => withExchange (works M z)⟩

theorem marker :
    ∃ L : Int, 0 < L ∧ L % 2 = 1 ∧ ∀ h : Host, ∃ m : Sites,
    ∀ {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape),
      MarkerReduction h L (m ++ sites .serial h M z) (∃ k, StopsIn (U15Universal.sourceStep M) k z) := by
  obtain ⟨D,install⟩ := marker_large
  let L := 2*max 0 D + 1
  have odd : L%2=1 := by omega
  refine ⟨L,by omega,odd,fun h => ?_⟩
  obtain ⟨m,_,works⟩ := install L (by omega) odd h
  exact ⟨m,works⟩

theorem marker_binary {h : Host} {L : Int} {m : Sites}
    (hm : ∀ {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape),
      MarkerReduction h L (m ++ sites .serial h M z) (∃ k, StopsIn (U15Universal.sourceStep M) k z))
    (bits : Bits) : MarkerReduction h L (m ++ binarySites .serial h bits) (haltingCode bits) := by
  rw [← read_halts]
  let z := Weak.InstanceBinary.read bits
  exact hm z.machine (z.state,z.tape)

end CA.Strong
