import SerialLoader

/-! Sparse input for the single-line layout. Enumerate just one enable
    packet and the true bits of the validity, left and right triples.
    No startup time or enclosing rectangle is traversed. -/
namespace CA.SerialLoader
open Gate
open SerialLine (enable first inputWrites burst)
open Stream15 hiding first
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def dataSlot (m k : Nat) : Index × Nat := (1, first m 0 + 12*k - 1)

/-- Scan the word once, avoiding repeated indexed reads from a linked list. -/
def slots (w : Word) : List (Index × Nat) :=
  (0,enable w.m) :: ((Serial.encode w.x.row).zipIdx.filter Prod.fst).map
    (fun p => dataSlot w.m p.2)

theorem slots_eq (w : Word) : slots w =
    (0,enable w.m) :: ((List.range (3*w.x.row.length)).filter (Serial.bit w.x.row)).map
      (dataSlot w.m) := by
  have positions : (Serial.encode w.x.row).zipIdx =
      (List.range (3*w.x.row.length)).map (fun k => (Serial.bit w.x.row k,k)) := by
    apply List.ext_getElem (by simp [Serial.size])
    intro k h _
    rw [List.getElem_zipIdx,List.getElem_map,List.getElem_range]
    have bound : k < (Serial.encode w.x.row).length := by rwa [List.length_zipIdx] at h
    rw [Serial.bit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Nat.zero_add]
    rfl
  rw [slots,positions,List.filter_map,List.map_map]
  rfl

def packetAt (z : Point) (s : Index × Nat) : Sites :=
  pose (alongLine (anchor z s.1) .Y (-16-(s.2:Int)*Fabric.Q)) .Y H

def packets (z : Point) (w : Word) : Sites := (slots w).flatMap (packetAt z)

private theorem start_pos (m : Nat) : 1 < first m 0 := by
  unfold first Together.atSlot
  omega

theorem sent (w : Word) (j : Index) (q : Nat) :
    (j,q) ∈ slots w ↔ w.bit j q = true := by
  simp only [slots_eq,List.mem_cons,Prod.mk.injEq,List.mem_map,List.mem_filter,List.mem_range,
    dataSlot,Word.bit]
  rcases ((show ∀ j : Index, j=0 ∨ j=1 by decide) j) with rfl|rfl
  · simp
  simp only [show (1:Index) ≠ 0 by decide,ite_false,false_and,false_or,
    inputWrites,show q+1 ≠ 0 by omega,decide_false,Bool.false_or,burst]
  have := start_pos w.m
  constructor
  · rintro ⟨k,⟨_,b⟩,_,e⟩
    rw [if_pos (by omega),show (q+1-first w.m 0)/12 = k by omega,b]
  intro on
  split at on
  · let k := (q+1-first w.m 0)/12
    have lt : k < 3*w.x.row.length := by
      apply Classical.byContradiction; intro h
      have off := Serial.outside w.x.row k (by omega)
      exact Bool.false_ne_true (off.symm.trans on)
    exact ⟨k,⟨lt,on⟩,trivial,by unfold k; omega⟩
  contradiction

theorem load_correct (z : Point) (w : Word) : draw (packets z w) = load z w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [packets,draw,decide_eq_true_eq,List.mem_flatMap,load,List.any_eq_true,
    List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨j,q⟩,hs,inH⟩
    have b := (sent w j q).mp hs
    have early : q < w.size := by
      apply Classical.byContradiction; intro late
      exact Bool.false_ne_true (((w.train j).finite q (by exact Nat.le_of_not_lt late)).symm.trans b)
    exact ⟨j,(show ∀ i : Index, i ∈ List.finRange 2 by decide) j,q,early,b,inH⟩
  · rintro ⟨j,_,q,_,b,inH⟩
    exact ⟨(j,q),(sent w j q).mpr b,inH⟩

#print axioms load_correct
end CA.SerialLoader
