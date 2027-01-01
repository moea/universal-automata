import Universal.BlockLower

/-! Propagation for typical labelled cross rules. In either horizontal direction
there are q⁴ disjoint pairs of entries that can transmit a change from 0 to 1.
An exceptional table can omit the corresponding pair of outputs at every trial,
which gives a short code for it. -/
namespace CA.Typical
open BlockLower

/-- A finite form of the estimate for missing a prescribed outcome in
independent trials. Keep the constant and linear terms of the binomial. -/
theorem half_pow {a : Nat} (ha : 2 ≤ a) : (a-1)^a * 2 ≤ a^a := by
  let k := a-1
  have step (n : Nat) : k^n * (k+n) ≤ a^n * k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have base : k * (k + n.succ) ≤ (k+n) * a := by
        have h : a = k+1 := by unfold k; omega
        rw [h, Nat.add_succ, Nat.mul_succ, Nat.mul_add (k+n),
          Nat.mul_one, Nat.mul_comm k (k+n)]
        omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ base)
      rw [← Nat.mul_assoc, Nat.mul_right_comm (a^n)]
      exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_right (c := k) _ (by unfold k; omega)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by unfold k; omega)) (step a)

private theorem twice_le_two_pow {n : Nat} (hn : 2 ≤ n) : 2 * n ≤ 2^n := by
  have h := Nat.lt_two_pow_self (n := n-1)
  have e : n = (n-1).succ := by omega
  rw [show 2^n = 2^(n-1)*2 from (congrArg (fun i => 2^i) e).trans (Nat.pow_succ _ _)]
  omega

variable {q : Nat}

private abbrev RowCode (q : Nat) := Fin (q*q-1) × (Fin (q-2) → Fin q)
private abbrev Book (q : Nat) := Fin q → Fin q → Fin q → Fin q → RowCode q

private def book (q : Nat) : Coded (Book q) :=
  let row := (Coded.fin (q*q-1)).prod ((Coded.fin q).vector (q-2))
  (((row.vector q).vector q).vector q).vector q

private theorem book_size (q : Nat) :
    (book q).m = ((q*q-1)*q^(q-2))^(q^4) := by
  simp only [book, Coded.vector_size, Coded.prod, Coded.fin, ← Nat.pow_mul]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- The missing pair saves a factor two per q² trials. The q⁴ trials
therefore cover both the choice of direction and two base-q digits. -/
private theorem size_bound (hq : 2 ≤ q) :
    ((book q).sum (book q)).m ≤ q^(q^5-2) := by
  have h2 := Nat.le_trans hq (Nat.le_pow (a := q) (b := 2) (by decide))
  have h5 := Nat.le_trans hq (Nat.le_pow (a := q) (b := 5) (by decide))
  have eq : q*q = q^2 := (Nat.pow_two _).symm
  have h : (q^2-1)^(q^4) * (2*q^2) ≤ (q^2)^(q^4) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (twice_le_two_pow h2))
    rw [show q^4 = q^2 * q^2 by rw [← Nat.pow_add]]
    rw [Nat.pow_mul, ← Nat.mul_pow, Nat.pow_mul (q^2) (q^2)]
    exact Nat.pow_le_pow_left (half_pow h2) _
  apply Nat.le_of_mul_le_mul_right (c := q^2) _ (by omega)
  rw [← Nat.pow_add, Nat.sub_add_cancel h5]
  simp only [Coded.sum, book_size, eq, ← Nat.mul_two, Nat.mul_pow]
  rw [Nat.mul_right_comm _ ((q^(q-2))^(q^4)), Nat.mul_right_comm _ ((q^(q-2))^(q^4)),
      Nat.mul_assoc _ 2 (q^2)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [← Nat.mul_pow, ← Nat.pow_add, Nat.add_sub_cancel' hq, ← Nat.pow_mul,
    Nat.mul_comm q (q^4), ← Nat.pow_succ]
  exact Nat.le_refl _

/-- Vary the neighbour on the west for true, east for false. -/
private def line (west : Bool) (f : Table q q) (c a u d t : Fin q) : Fin q :=
  if west then f c t a u d else f c a t u d

private def zero (h : 2 ≤ q) : Fin q := ⟨0, by omega⟩
private def one (h : 2 ≤ q) : Fin q := ⟨1, by omega⟩

private def Omits (h : 2 ≤ q) (f : Table q q) (west : Bool) : Prop :=
  ∀ c a u d, ¬ (line west f c a u d (zero h) = zero h ∧
    line west f c a u d (one h) = one h)

/-- Remove the forbidden output pair from its alphabet. -/
private def skip {n : Nat} (hn : 2 ≤ n) (cut i : Fin n) : Fin (n-1) :=
  ⟨if i.val < cut.val then i.val else i.val-1, by split <;> omega⟩

private theorem skip_inj {n : Nat} (hn : 2 ≤ n) {cut i j : Fin n}
    (hi : i ≠ cut) (hj : j ≠ cut) (h : skip hn cut i = skip hn cut j) : i = j := by
  have e := congrArg Fin.val h
  simp only [skip] at e
  split at e <;> split at e <;> omega

private def pair (q : Nat) := (Coded.fin q).prod (Coded.fin q)

private theorem pair_inj {x y : Fin q × Fin q} (e : (pair q).enc x = (pair q).enc y) :
    x = y := by
  simpa only [Coded.dec_enc] using congrArg (pair q).dec e

private def pack (h : 2 ≤ q) (v : Fin q → Fin q) : RowCode q :=
  (skip (Nat.le_trans h (Nat.le_mul_of_pos_right q (show 0 < q by omega)))
    ((pair q).enc (zero h, one h)) ((pair q).enc (v (zero h), v (one h))),
    fun i => v ⟨i.val+2, by omega⟩)

private theorem pack_inj (h : 2 ≤ q) {v w : Fin q → Fin q}
    (hv : ¬ (v (zero h) = zero h ∧ v (one h) = one h))
    (hw : ¬ (w (zero h) = zero h ∧ w (one h) = one h))
    (e : pack h v = pack h w) : v = w := by
  have aux (u : Fin q → Fin q) (hu : ¬ (u (zero h) = zero h ∧ u (one h) = one h)) :
      (pair q).enc (u (zero h),u (one h)) ≠ (pair q).enc (zero h,one h) := by
    intro eq
    exact hu (Prod.mk.inj (pair_inj eq))
  have eq := pair_inj (skip_inj (Nat.le_trans h (Nat.le_mul_of_pos_right q (show 0 < q by omega)))
    (aux v hv) (aux w hw) (congrArg Prod.fst e))
  obtain ⟨e₀,e₁⟩ := Prod.mk.inj eq
  funext i
  by_cases h₀ : i = zero h
  · rw [h₀,e₀]
  by_cases h₁ : i = one h
  · rw [h₁,e₁]
  have hz : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have ho : i.val ≠ 1 := fun h => h₁ (Fin.ext h)
  let j : Fin (q-2) := ⟨i.val-2, by omega⟩
  have r : i = (⟨j.val+2,by omega⟩ : Fin q) := by
    apply Fin.ext; simp [j]; omega
  rw [r]
  exact congrFun (congrArg Prod.snd e) j

private def writeBook (h : 2 ≤ q) (west : Bool) (f : Table q q) : Book q :=
  fun c a u d => pack h (line west f c a u d)

private theorem readBook (h : 2 ≤ q) {f f' : Table q q} {west : Bool}
    (hf : Omits h f west) (hf' : Omits h f' west)
    (e : writeBook h west f = writeBook h west f') : f = f' := by
  have eq (c a u d t : Fin q) : line west f c a u d t = line west f' c a u d t :=
    congrFun (pack_inj h (hf c a u d) (hf' c a u d)
      (congrFun (congrFun (congrFun (congrFun e c) a) u) d)) t
  funext c w r u d
  cases west
  · exact eq c w u d r
  · exact eq c r u d w

/-- Failure of the horizontal propagation bound in at least one simulation. -/
def SpeedBad (F : Automaton Bool) (R : Nat) (f : Table q q) : Prop :=
  ∃ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy ∧
    (↑(R*g) : Int) < w + ↑dx.natAbs

/-- A simulation faster than the cone bound cannot have a transmitting
pair in the direction opposite the drift. Induct over columns of the
two codewords, beginning at the edge away from the changed input. -/
private theorem speed_omits {F : Automaton Bool} {R : Nat} (hq : 2 ≤ q)
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R)
    {f : Table q q} (bad : SpeedBad F R f) : ∃ west, Omits hq f west := by
  obtain ⟨w,g,dx,dy,⟨φ,pos,_,inj,reset⟩,slow⟩ := bad
  let west := decide (0 ≤ dx)
  let col : Int := if 0 ≤ dx then -1 else 1
  refine ⟨west, ?_⟩
  intro c a u d pair
  let input : Fin q → Config (Fin q) := fun t x y =>
    if x = col then t else if x ≠ 0 then a else if y < 0 then u else if y = 0 then c else d
  have centre (t : Fin q) : (VN f).step (input t) 0 0 = line west f c a u d t := by
    rw [VN_step]
    by_cases h : 0 ≤ dx <;> simp [input,col,line,west,h]
  let rank := fun i : Int => if 0 ≤ dx then w-1-i else i
  have agree (k : Nat) : ∀ i j : Int, 0 ≤ i → i < w → rank i < k → 0 ≤ j → j < w →
      φ (zero hq) i j = φ (one hq) i j := by
    induction k with
    | zero => intros; unfold rank at *; split at * <;> omega
    | succ k ih =>
      intro i j hi hi' before hj hj'
      have out := cone radius g (enc w φ (input (zero hq))) (enc w φ (input (one hq)))
          (i+dx) (j+dy) (by
        intro x y left right
        simp only [enc, input]
        by_cases changed : x / w = col
        · rw [ite_eq_left changed, ite_eq_left changed]
          have repr := Int.emod_add_mul_ediv x w
          rw [changed] at repr
          refine ih _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos) ?_
            (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos)
          by_cases h : 0 ≤ dx <;>
            simp only [rank,col,h,ite_true,ite_false,Int.mul_one,Int.mul_neg_one] at before repr ⊢ <;>
            omega
        · rw [ite_eq_right changed, ite_eq_right changed])
      rw [reset, reset] at out
      simpa only [enc, Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj',
        Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj', centre, pair.1, pair.2] using out
  have same := inj (zero hq) (one hq)
    (fun i j hi hi' => agree w.toNat i j hi hi' (by unfold rank; split <;> omega))
  exact Nat.zero_ne_one (congrArg Fin.val same)

/-- At most q^(q^5-2) labelled rules can violate the propagation bound.
The code stores the direction of a missing witness and the compressed
list of all q⁴ trials in that direction. -/
theorem speed_count (F : Automaton Bool) {R q : Nat} (hq : 1024 ≤ q)
    (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R) :
    ∃ code : (f : Table q q) → Fin (q^(q^5-2)),
      ∀ f f', SpeedBad F R f → SpeedBad F R f' → code f = code f' → f = f' := by
  classical
  have h : 2 ≤ q := by omega
  let dir := fun f : Table q q => if Omits h f false then false else true
  let saved : Table q q → Book q ⊕ Book q := fun f =>
    if dir f then .inr (writeBook h true f) else .inl (writeBook h false f)
  let books := (book q).sum (book q)
  have choice (f : Table q q) (bad : SpeedBad F R f) : Omits h f (dir f) := by
    unfold dir
    split
    · assumption
    · obtain ⟨b,hb⟩ := speed_omits h radius bad
      cases b
      · contradiction
      · exact hb
  refine ⟨fun f => Fin.castLE (size_bound h) (books.enc (saved f)), ?_⟩
  intro f f' bad bad' e
  have eq : books.enc (saved f) = books.enc (saved f') := by
    have hh := congrArg Fin.val e
    exact Fin.ext hh
  have same : saved f = saved f' := by
    simpa only [Coded.dec_enc] using congrArg books.dec eq
  have hf := choice f bad
  have hf' := choice f' bad'
  cases d : dir f <;> cases d' : dir f' <;>
    simp only [saved, d, d', Bool.false_eq_true, ite_true, ite_false, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at same hf hf' <;>
    exact readBook h hf hf' same

end CA.Typical
