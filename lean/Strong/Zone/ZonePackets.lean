import ZoneLoader

/-! Sparse input for the zone layout: one enable packet, two park pulses
    and the true bits of the validity, left and right triples. No empty slot
    is traversed. -/
namespace CA.ZoneLoader
open Gate
open CA.Echo.Zone
open Stream15 hiding first
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def dataSlot (a0 k : Nat) : Index × Nat := (1, origin a0 + 384*k - 1)

/-- Scan the word once, avoiding repeated indexed reads from a linked list. -/
def slots (w : Word) : List (Index × Nat) :=
  (0,enable w.a0) :: (1,u1 w.a0-1) :: (1,u2 w.a0-1) ::
    ((Serial.encode w.x.row).zipIdx.filter Prod.fst).map (fun p => dataSlot w.a0 p.2)

theorem slots_eq (w : Word) : slots w =
    (0,enable w.a0) :: (1,u1 w.a0-1) :: (1,u2 w.a0-1) ::
      ((List.range (3*w.x.row.length)).filter (Serial.bit w.x.row)).map (dataSlot w.a0) := by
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

theorem start_pos (a0 : Nat) : 5 < u1 a0 ∧ u1 a0 < u2 a0 ∧ u2 a0 + 12 ≤ origin a0 := by
  unfold origin u2 u1
  omega

theorem sent (w : Word) (j : Index) (q : Nat) :
    (j,q) ∈ slots w ↔ w.bit j q = true := by
  obtain ⟨p1,p2,p3⟩ := start_pos w.a0
  simp only [slots_eq,List.mem_cons,Prod.mk.injEq,List.mem_map,List.mem_filter,List.mem_range,
    dataSlot,Word.bit]
  rcases ((show ∀ j : Index, j=0 ∨ j=1 by decide) j) with rfl|rfl
  · simp
  simp only [show (1:Index) ≠ 0 by decide,ite_false,false_and,false_or,true_and]
  rw [start_writes _ _ _ (by omega)]
  constructor
  · rintro (e | e | ⟨k,⟨_,b⟩,e⟩)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr ⟨k,b,by unfold origin at e p3; omega⟩))
  · rintro (e | e | e | ⟨k,b,e⟩)
    · omega
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · have lt : k < 3*w.x.row.length := by
        apply Classical.byContradiction; intro h
        have off := Serial.outside w.x.row k (by omega)
        exact Bool.false_ne_true (off.symm.trans b)
      exact .inr (.inr ⟨k,⟨lt,b⟩,by unfold origin; omega⟩)

theorem load_correct (z : Point) (w : Word) : draw (packets z w) = load z w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [packets,draw,decide_eq_true_eq,List.mem_flatMap,load,List.any_eq_true,
    List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨j,q⟩,hs,inH⟩
    have b := (sent w j q).mp hs
    have early := w.early j q b
    exact ⟨j,(show ∀ i : Index, i ∈ List.finRange 2 by decide) j,q,by omega,b,inH⟩
  · rintro ⟨j,_,q,_,b,inH⟩
    exact ⟨(j,q),(sent w j q).mpr b,inH⟩

#print axioms load_correct
end CA.ZoneLoader
