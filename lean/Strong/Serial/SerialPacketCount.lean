import SerialPackets

/-! Exact number of distinct live input cells. The enable packet, one
    validity packet per letter and the true side bits are all disjoint.
    With the detector at its final location, these cells also lie beyond
    the square enclosing the entire fixed apparatus. -/
namespace CA.SerialLoader
open Gate
open Stream15
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

private theorem bit_count (xs : List Letter) :
    (List.range (3*xs.length)).countP (Serial.bit xs) =
      xs.length + xs.countP Prod.fst + xs.countP Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ,show 3*xs.length+3 = ((3*xs.length+1)+1)+1 by rfl,
      List.range_succ_eq_map,List.range_succ_eq_map,List.range_succ_eq_map]
    simp only [List.countP_cons,List.countP_map,Function.comp_def,Serial.bit,Serial.encode,
      List.getD_cons_succ,List.getD_cons_zero,ite_true]
    unfold Serial.bit at ih
    omega

/-- Exactly one enable pulse, plus the population count of the serial word. -/
theorem slot_count (w : Word) : (slots w).length =
    1 + w.x.row.length + w.x.row.countP Prod.fst + w.x.row.countP Prod.snd := by
  rw [slots_eq,List.length_cons,List.length_map,← List.countP_eq_length_filter,bit_count]
  omega

theorem packet_count (z : Point) (w : Word) :
    (packets z w).length =
      7*(1 + w.x.row.length + w.x.row.countP Prod.fst + w.x.row.countP Prod.snd) ∧
    (packets z w).length ≤ 7*(1+3*w.x.row.length) := by
  have size (l : List (Index × Nat)) : (l.flatMap (packetAt z)).length = 7*l.length := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih,
        show (packetAt z i).length=7 by rfl]
      omega
  rw [packets,size,slot_count]
  have := List.countP_le_length (l:=w.x.row) (p:=Prod.fst)
  have := List.countP_le_length (l:=w.x.row) (p:=Prod.snd)
  omega

theorem slots_unique (w : Word) : (slots w).Nodup := by
  rw [slots_eq,List.nodup_cons]
  constructor
  · simp [dataSlot]
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.Pairwise.filter _ List.nodup_range)
    intro i j different same
    have pos : 1 < SerialLine.first w.m 0 := by unfold SerialLine.first Together.atSlot; omega
    apply different
    simp only [dataSlot,Prod.mk.injEq] at same
    omega

private theorem footprint (z : Point) (s : Index × Nat) (a : Point) (ha : a ∈ packetAt z s) :
    z.1+z.2+2*column s.1 ≤ a.1+a.2 ∧ a.1+a.2 ≤ z.1+z.2+2*column s.1+2 ∧
    z.1-z.2+2*row-2*(s.2:Int)*Fabric.Q-30 ≤ a.1-a.2 ∧
      a.1-a.2 ≤ z.1-z.2+2*row-2*(s.2:Int)*Fabric.Q-24 := by
  unfold packetAt pose at ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have b : ∀ p ∈ H, -1 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 1 ∧ 1 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 7 := by decide
  have := b _ hp
  simp only [anchor,alongLine,Gate.Frame.act,Fabric.Q]
  omega

theorem packet_separation (z : Point) (i j : Index × Nat) (ne : i ≠ j) :
    Separate (packetAt z i) (packetAt z j) := by
  intro a ha b hb close
  have h := footprint _ _ _ ha
  have g := footprint _ _ _ hb
  unfold Close at close
  simp only [column,Fabric.Q] at h g
  apply ne
  exact Prod.ext (Fin.ext (by omega)) (by omega)

theorem packets_unique (z : Point) (w : Word) : (packets z w).Nodup := by
  unfold List.Nodup packets
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    unfold packetAt pose
    rw [List.pairwise_map]
    have nodup : H.Nodup := by decide
    apply List.Pairwise.imp _ nodup
    intro p q ne h
    simp only [Gate.Frame.act,Prod.mk.injEq] at h
    exact ne (Prod.ext (by omega) (by omega))
  · apply List.Pairwise.imp _ (slots_unique w)
    intro i j ne a ha b hb eq
    exact packet_separation z i j ne a ha b hb (by rw [eq]; unfold Close; omega)

theorem outside_square (z : Point)
    (translation : -(2^150) ≤ z.1 ∧ z.1 ≤ 2^150 ∧ -(2^150) ≤ z.2 ∧ z.2 ≤ 2^150)
    (w : Word) (a : Point) (ha : a ∈ packets z w) :
    a.1 < -(2^160)-4 ∧ 2^160+4 < a.2 := by
  obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp ha
  have late : 0 < s.2 := by
    rw [slots_eq] at hs
    rcases List.mem_cons.mp hs with rfl|rest
    · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp rest
    unfold dataSlot SerialLine.first Together.atSlot
    simp only
    omega
  have b := footprint _ _ _ hit
  have := s.1.isLt
  simp only [column,row,Fabric.Q] at b
  omega

#print axioms slot_count
#print axioms packet_count
#print axioms packets_unique
#print axioms outside_square
end CA.SerialLoader
