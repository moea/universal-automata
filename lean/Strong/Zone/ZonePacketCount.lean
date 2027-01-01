import ZonePackets

/-! Exact number of distinct live input cells. The enable packet, the two
    park packets, one validity packet per letter and the true side bits are
    all disjoint. They lie outside the square that encloses the fixed part
    of the drawing. -/
namespace CA.ZoneLoader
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

/-- One enable pulse, two park pulses and the population count of the word. -/
theorem slot_count (w : Word) : (slots w).length =
    3 + w.x.row.length + w.x.row.countP Prod.fst + w.x.row.countP Prod.snd := by
  rw [slots_eq,List.length_cons,List.length_cons,List.length_cons,List.length_map,← List.countP_eq_length_filter,bit_count]
  omega

theorem packet_count (z : Point) (w : Word) :
    (packets z w).length =
      7*(3 + w.x.row.length + w.x.row.countP Prod.fst + w.x.row.countP Prod.snd) ∧
    (packets z w).length ≤ 7*(3+3*w.x.row.length) := by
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
  obtain ⟨p1,p2,p3⟩ := start_pos w.a0
  have inj : (((List.range (3*w.x.row.length)).filter (Serial.bit w.x.row)).map
      (dataSlot w.a0)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.Pairwise.filter _ List.nodup_range)
    intro i j different same
    apply different
    simp only [dataSlot,Prod.mk.injEq] at same
    omega
  have late (k : Nat) (s : Index × Nat) (h : s ∈ ((List.range (3*w.x.row.length)).filter
      (Serial.bit w.x.row)).map (dataSlot w.a0)) (e : s = (1,k)) : origin w.a0 ≤ k+1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [dataSlot,Prod.mk.injEq] at e
    omega
  rw [slots_eq,List.nodup_cons,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,?_,inj⟩
  · simp [dataSlot]
  · rw [List.mem_cons]
    rintro (e|h)
    · simp only [Prod.mk.injEq,true_and] at e
      omega
    · have := late _ _ h rfl
      omega
  · intro h
    have := late _ _ h rfl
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
    obtain ⟨p1,p2,p3⟩ := start_pos w.a0
    rw [slots_eq] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ 4*w.a0+1 by have := w.first; omega)
      simp only [enable]
      omega
    rcases List.mem_cons.mp hs with rfl|hs
    · simp only; omega
    rcases List.mem_cons.mp hs with rfl|hs
    · simp only; omega
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
    simp only [dataSlot]
    omega
  have b := footprint _ _ _ hit
  have := s.1.isLt
  simp only [column,row,Fabric.Q] at b
  omega

#print axioms slot_count
#print axioms packet_count
#print axioms packets_unique
#print axioms outside_square
end CA.ZoneLoader
