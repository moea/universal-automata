import Physical
import Offsets

/-!
Size of the explicit three-word input for elementary Rule 54.
We allow arbitrary periods, cuts and translations of the two-sided row.
The lower bound is for the specified compiler. See Logspace.md for
the implication for transducers and the scope of the result.
-/
namespace Detector.InputSize
open Rule54Lean Rule54 SourceMachine U15Universal U15BiTag U15Print Clockwise
open Detector.Program (bank)

private theorem tokens_zeros (k : Nat) :
    (tokens (List.replicate k false)).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tokens] at *
    rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih]
    change 2 + _ = _
    omega

private theorem data_length {n : Nat} (w : List Bool) :
    28 * w.length ≤ (tokens (frames alphabet (controls n)
      (w.map fun b => .inl (.data (.bit b))))).length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons b w ih =>
    unfold frames tokens at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_append,List.length_append]
    have size : 28 ≤ (tokens (frame alphabet (controls n) (.inl (.data (.bit b))))).length := by
      cases b <;> rw [frame] <;> decide
    unfold tokens at size
    rw [List.length_cons]
    omega

/-- A source bit beyond the head adds at least 28 cells to the right
tape, including one final mark even when the source bit is blank. -/
theorem tape_length {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (t : Tape) :
    28 * (t.left.length + t.right.length) + 156 ≤
      (UniversalCheckpoint.initialTape M (i,t)).right.length := by
  let e : Q (Fin n) := .seek i t.head
  have h : 80 ≤ (tokens (frame alphabet (controls n) (.inr (some e)))).length := by
    rw [frame,tokens_zeros,nE]
    change 80 ≤ 2*(10*(4*(_+1)))
    omega
  have a : (tokens (frame alphabet (controls n) (.inl .mark))).length = 8 := rfl
  have b : (tokens (frame alphabet (controls n) (.inl (.data .boundary)))).length = 68 := rfl
  have l := data_length (n:=n) t.left.reverse
  have r := data_length (n:=n) t.right
  rw [List.length_reverse] at l
  change _ ≤ (tokens (frames alphabet (controls n) (nwEncoding i t))).length
  rw [nwEncoding_form,around]
  simp only [frames,tokens,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.length_append,
    List.length_nil,Function.comp_def] at *
  unfold e at h
  omega

private theorem tokens_high (w : List Bool) (h : 0 < w.length) :
    2 ^ ((tokens w).length - 1) ≤ bits (tokens w) := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil => cases b <;> decide
    | cons a w =>
      have hpos : 0 < (tokens (a::w)).length := by
        cases a <;> simp [tokens,token]
      have hn := ih (by simp)
      generalize hz : tokens (a::w) = z at *
      cases b
      · change 2 ^ ((false :: true :: tokens (a::w)).length - 1) ≤ bits (false :: true :: tokens (a::w))
        rw [hz, List.length_cons, List.length_cons,
          show z.length + 1 + 1 - 1 = (z.length - 1) + 1 + 1 by omega, Nat.pow_succ,Nat.pow_succ]
        simp only [bits]; omega
      · change 2 ^ ((true :: tokens (a::w)).length - 1) ≤ bits (true :: tokens (a::w))
        rw [hz,List.length_cons,show z.length + 1 - 1 = (z.length - 1) + 1 by omega, Nat.pow_succ]
        simp only [bits]; omega

private theorem pair_length {α : Type} (x : α) (k : Nat) :
    (Tag.copies k [x,x]).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Tag.copies,List.length_append,ih]; simp; omega

set_option maxRecDepth 3000 in
private theorem seed_length (w : List Weighted.Letter) :
    (Weighted.encode (Weighted.seed w)).length = 198*w.length + 1188 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : (Weighted.bits (.real a)).length = 198 := by
      simp [Weighted.bits]; omega
    simp only [Weighted.encode, Weighted.seed,List.map_cons,List.cons_append,List.flatMap_cons,
      List.length_append,List.length_cons] at *
    omega

/-- The number of data slots on the physical row before any receiver. -/
theorem seed_lower {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (t : Tape) :
    396 * 2 ^ (28 * (t.left.length + t.right.length) + 155) ≤
      (input M (i,t)).length := by
  let u := UniversalCheckpoint.initialTape M (i,t)
  have h : 28 * (t.left.length + t.right.length) + 156 ≤ u.right.length := tape_length M i t
  have top : 2 ^ (u.right.length - 1) ≤ bits u.right := by
    let w := frames alphabet (controls n) (nwEncoding i t)
    change 28 * (t.left.length + t.right.length) + 156 ≤ (tokens w).length at h
    apply tokens_high w
    cases hw : w
    · rw [hw] at h; change _ ≤ 0 at h; omega
    · simp
  have size := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 28 * (t.left.length + t.right.length) + 155 ≤ u.right.length - 1 by omega)) top
  rw [compiled, Stations.seed,SourceMachine.initial,seed_length,List.length_map]
  change _ ≤ 198 * (SourceMachine.encode 0 u false).length + 1188
  simp only [SourceMachine.encode, Tag.encoding,List.length_append,pair_length]
  omega

/-- Bit 2 from the left in the first hexadecimal digit of slot j. -/
private def probe (j : Int) := 4*(j*Layout.P)+2

private theorem probe_eq (u : List Bool) (j : Int) :
    Layout.bit bank.cycle u (probe j) =
      (Layout.initial bank.cycle u (j * Layout.P)).getLsbD 1 := by
  rw [Layout.bit, ungroup,probe]
  rw [show (4*(j*Layout.P)+2)/4 = j*Layout.P by omega,
      show (4*(j*Layout.P)+2)%4 = 2 by omega]
  rfl

private theorem data_bit (u : List Bool) (j : Int) (lo : 1 ≤ j) (hi : j ≤ u.length) :
    Layout.bit bank.cycle u (probe j) = true := by
  have before : ¬(Layout.anchor u ≤ j*Layout.P ∧
      j*Layout.P < Layout.anchor u + (Layout.pulse.length : Int)) := by
    unfold Layout.anchor Layout.P
    omega
  rw [probe_eq, Layout.initial, if_neg before, Int.mul_ediv_cancel _ (by decide : Layout.P ≠ 0),
    Int.mul_emod_left]
  dsimp only
  rw [if_neg (show ¬j ≤ 0 by omega),if_pos hi]
  cases u[((u.length:Int)-j).toNat]?.getD false <;> rfl

private theorem receiver_bit (u : List Bool) (j : Int) (hi : (u.length:Int)+1 ≤ j) :
    Layout.bit bank.cycle u (probe j) = false := by
  rw [probe_eq, Layout.right_agrees _ _ _ (by unfold Layout.P; omega)]
  rw [Layout.rightRef, Int.mul_emod_left]
  rfl

private theorem cycle_head : bank.cycle[0]? = some (Manifest.subtractor 3) := by
  have h : (bank.batch 0)[0]? = some (Manifest.subtractor 3) := by
    have H := Program.header 0
    cases e : bank.batch 0 with
    | nil => rw [e] at H; contradiction
    | cons a w => rw [e] at H; exact H
  change ((List.range (395+1)).flatMap bank.batch)[0]? = _
  rw [List.range_succ_eq_map,List.flatMap_cons,List.getElem?_append_left (bank.positive _),h]

private theorem station_bit (u : List Bool) (j : Int) (lo : j ≤ 0) (hj : (-j)%56897671 = 0) :
    Layout.bit bank.cycle u (probe j) = false := by
  have len : (bank.cycle.length:Int) = 56897671 := Program.offsets.1
  rw [probe_eq,Layout.left_agrees _ _ _ (by unfold Layout.P; omega)]
  rw [Layout.leftRef,Int.mul_emod_left, Int.mul_ediv_cancel _ (by decide : Layout.P ≠ 0)]
  rw [Layout.leftWord,len,hj]
  change (Layout.atDigit (bank.cycle[0]?.getD []) 0).getLsbD 1 = false
  rw [cycle_head]
  rfl

private theorem left_iter {a : Row} {x p : Int} (h : LeftPeriodic a x p)
    (i : Int) (hi : i ≤ x) (k : Nat) : a (i-k*p) = a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 0 ≤ (k:Int)*p := Int.mul_nonneg (by omega) (Int.le_of_lt h.1)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.sub_sub,h.2 _ (by omega),ih]

private theorem right_iter {a : Row} {x p : Int} (h : RightPeriodic a x p)
    (i : Int) (hi : x ≤ i) (k : Nat) : a (i+k*p) = a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 0 ≤ (k:Int)*p := Int.mul_nonneg (by omega) (Int.le_of_lt h.1)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,h.2 _ (by omega),ih]

/-- Allow any lengths for the periods and any cuts, including shifted presentations.
The last bit of the left tail is at x. The first bit of the right tail is at y. -/
theorem middle_slots {u : List Bool} (enough : 56897671 ≤ u.length)
    {x y p q : Int} (l : LeftPeriodic (Layout.bit bank.cycle u) x p)
    (r : RightPeriodic (Layout.bit bank.cycle u) y q) :
    67108864 * ((u.length:Int) - 56897671) + 1 ≤ y - x - 1 := by
  have first : x < probe 56897671 := by
    apply Decidable.byContradiction; intro h
    have hp := l.1
    have eq := left_iter l _ (by omega : probe 56897671 ≤ x) 3818338065055744
    let j := 56897671 - 56897671*p
    have modj : (-j)%56897671 = 0 := by unfold j; omega
    rw [show probe 56897671 - (3818338065055744:Nat)*p = probe j by
      unfold probe Layout.P j; omega, station_bit u j (by unfold j; omega) modj,
      data_bit u _ (by decide) (by omega)] at eq
    contradiction
  have last : probe u.length < y := by
    apply Decidable.byContradiction; intro h
    have hq := r.1
    have eq := right_iter r _ (by omega : y ≤ probe u.length) 67108864
    rw [show probe u.length + (67108864:Nat)*q = probe ((u.length:Int)+q) by
      unfold probe Layout.P; omega, receiver_bit u _ (by omega),
      data_bit u _ (by omega) (by omega)] at eq
    contradiction
  unfold probe Layout.P at *
  omega

/-- Every explicit ultimately periodic presentation of the compiled row needs
an exponentially long middle, even if we change the origin or either period. -/
theorem middle_lower {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (t : Tape)
    {x y p q : Int}
    (l : LeftPeriodic (Layout.bit bank.cycle (input M (i,t))) x p)
    (r : RightPeriodic (Layout.bit bank.cycle (input M (i,t))) y q) :
    2 ^ (28 * (t.left.length + t.right.length) + 155) ≤ (y-x-1).toNat := by
  let d := 28 * (t.left.length + t.right.length)
  have k : 2^155 ≤ 2^(d + 155) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold d at k
  have upper := seed_lower M i t
  have bound := middle_slots (by omega) l r
  omega

#print axioms tape_length
#print axioms seed_lower
#print axioms middle_slots
#print axioms middle_lower
end Detector.InputSize
