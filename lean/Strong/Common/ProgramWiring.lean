import Pipeline
import HSignals

/-! Correspondence of the finite physical ports to actual board signals,
including the labels on every bank crossing. -/
namespace CA.Board.Program
open Stream15 CA.Echo
open CA.Echo.Port.Cross.Layout (Traffic Index)
open CA.Fabric.Path (readId loaderId writeId probeId crossId Alignment)
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable (P : Program)

def run : Gate.Node.Row.Run where
  e := E P
  start := P.initial
  tick := P.next

def bank (i : Index) : Nat := if i.val<5 then 1 else 2
def lane (i : Index) : Lane := ⟨(i.val-1)%4,by omega⟩

def traffic : Traffic where
  W := fun i => if i=0 then Port.clockWrite else
    Port.writes P.m 6 P.x.row.length (bank i) (track (project (lane i)) P.rows)
  A := fun i => if i=0 then Port.clockRead else Port.listens (bank i)
  ok := by
    intro i
    split
    · exact Port.clock_ok
    exact Port.bank_ok _ _ _ _ (by decide) _
  buses := fun q j => P.run.s (crossId j) q

def train := (Loader.ofFrame P.m P.x P.pos).train

theorem clock_mark : P.traffic.W 0 = Port.clockWrite := rfl

theorem start_blank (i : Index) (ne : i≠0) : P.traffic.W i 0=false := by
  simp only [traffic,ne,ite_false]
  cases z : Port.writes P.m 6 P.x.row.length (bank i) (track (project (lane i)) P.rows) 0
  · rfl
  obtain ⟨n,j,_,_,_,eq⟩ := (Port.writes_iff _ _ _ _ _ _).mp z
  unfold slot at eq
  omega

private theorem input_at (i q : Nat) (lo : 48 ≤ i) (hi : i < 67) :
    P.run.s i q = P.inputs q i :=
  (Board.input (E P q) i (by omega) hi).trans (P.at_input q i lo)

theorem send_to (j : Fin 10) : P.run.s (loaderId j) = (P.train j).bits := by
  funext q
  have valid : ∀ j : Fin 10, 48 ≤ loaderId j ∧ loaderId j < 67 := by decide +kernel
  rw [P.input_at _ q (valid _).1 (valid _).2]
  have choices : ∀ j : Fin 10, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨
      j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by decide
  rcases choices j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem indices : ∀ i : Index, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨
    i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide

theorem read_wire (i : Index) : P.run.s (readId i) =
    Port.reply (P.traffic.W i) (P.traffic.A i) := by
  funext q
  have valid : ∀ j : Index, 48 ≤ readId j ∧ readId j < 67 := by decide +kernel
  rw [P.input_at _ q (valid _).1 (valid _).2,←raw_eq P.z _ _ (P.traffic.ok i)]
  rcases indices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem trigger (i : Index) : P.run.s (probeId i) = fun q => P.traffic.A i (q+1) := by
  funext q
  obtain ⟨a,b,c⟩ := P.probes q
  rcases indices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c
  · exact a
  · exact a
  · exact a
  · exact a
  · exact b
  · exact b
  · exact b
  · exact b

theorem write_wire (i : Index) (ne : i≠0) (q : Nat) :
    P.run.s (writeId i) q = P.issued (bank i) (lane i) (q+1) := by
  have valid : ∀ j : Index, j≠0 → 2≤writeId j ∧ writeId j<48 := by decide +kernel
  change signal (E P q) (writeId i) = _
  rw [Board.input _ _ (valid _ ne).1 (by have := (valid _ ne).2; omega)]
  simp only [issued,Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel]
  rcases indices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals rfl

def CorrectWrites := ∀ c j, c=1 ∨ c=2 →
  P.issued c j = Port.writes P.m 6 P.x.row.length c (track (project j) P.rows)

theorem alignment (h : P.CorrectWrites) : Alignment P.run.s P.traffic P.train := by
  refine ⟨P.send_to,P.read_wire,?_,P.trigger,fun _ _ => rfl⟩
  intro i hi
  funext q
  rw [P.write_wire i hi q,h _ _ (by unfold bank; split <;> simp)]
  simp only [traffic,hi,ite_false]

#print axioms run
#print axioms start_blank
#print axioms alignment
end CA.Board.Program
