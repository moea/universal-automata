import Universal.Typical.Trace
import Universal.Typical.Speed

/-! Count exceptional lists of words. In a constant word or a collision,
one word is recoverable from the others. For a missing symbol, all the
entries lie in a smaller alphabet. -/
namespace CA.Typical

variable {q m : Nat}

/-- Omit a word whose value is fixed by the remaining words. -/
private theorem recoverable (j : Fin m) {p : Trace q m → Prop}
    (recover : ∀ z z', p z → p z' → (∀ i, i ≠ j → z i = z' i) → z j = z' j) :
    AtMost p (q^(5*(m-1))) := by
  obtain ⟨u,_,hu⟩ := exceptOne j
  rw [← traces_size]
  refine byCode _ (fun z i => z.val (u i)) ?_
  intro x y e
  have rest : ∀ i, i ≠ j → x.val i = y.val i := by
    intro i ne
    obtain ⟨k,rfl⟩ := (hu i).mp ne
    exact congrFun e k
  apply Subtype.ext
  funext i
  by_cases eq : i = j
  · subst i
    exact recover _ _ x.property y.property rest
  · exact rest i eq

private theorem constants (q m : Nat) :
    AtMost (fun z : Trace q m => ∃ j a, z j = fun _ => a)
      (m*q*q^(5*(m-1))) := by
  let p := fun (u : Fin m × Fin q) (z : Trace q m) => z u.1 = fun _ => u.2
  have each (u) : AtMost (p u) (q^(5*(m-1))) :=
    recoverable u.1 (fun _ _ h h' _ => h.trans h'.symm)
  exact (byCases ((Coded.fin m).prod (Coded.fin q)) p each).sub
    (fun _ ⟨j,a,e⟩ => ⟨(j,a),e⟩)

private theorem collisions (hq : 1024 ≤ q) (m : Nat) :
    AtMost (fun z : Trace q m =>
      ∃ (i : Fin (m+1)) (j : Fin m) (r : Fin 5), i.val < j.val+1 ∧
        z j = rotate (frame hq z i) r)
      ((m+1)*m*5*q^(5*(m-1))) := by
  let p := fun (u : (Fin (m+1) × Fin m) × Fin 5) (z : Trace q m) =>
    u.1.1.val < u.1.2.val+1 ∧ z u.1.2 = rotate (frame hq z u.1.1) u.2
  have each (u) : AtMost (p u) (q^(5*(m-1))) := by
    obtain ⟨⟨i,j⟩,r⟩ := u
    apply recoverable j
    intro z z' h h' rest
    have earlier : i.val < j.val+1 := h.1
    have eq : frame hq z i = frame hq z' i := by
      cases i using Fin.cases with
      | zero => rfl
      | succ k =>
        have ne : k ≠ j := by simp only [Fin.val_succ] at earlier; omega
        simpa only [frame, Fin.cases_succ] using rest k ne
    exact h.2.trans ((congrArg (fun x => rotate x r) eq).trans h'.2.symm)
  let c := ((Coded.fin (m+1)).prod (Coded.fin m)).prod (Coded.fin 5)
  exact (byCases c p each).sub (fun _ ⟨i,j,r,h⟩ => ⟨((i,j),r),h⟩)

private theorem misses (q m : Nat) :
    AtMost (fun z : Trace q m => ∃ a, ∀ j k, z j k ≠ a) (q*(q-1)^(5*m)) := by
  let p := fun (a : Fin q) (z : Trace q m) => ∀ j k, z j k ≠ a
  have each (a) : AtMost (p a) ((q-1)^(5*m)) := by
    obtain ⟨code,inj⟩ := (exceptOne a).bound
    rw [← traces_size]
    refine byCode _ (fun z j k => code ⟨z.val j k,z.property j k⟩) ?_
    intro x y e
    apply Subtype.ext
    funext j k
    exact congrArg Subtype.val (inj (congrFun (congrFun e j) k))
  exact byCases (Coded.fin q) p each

private theorem square_le_power (hq : 4 ≤ q) : q^2 ≤ 2^q := by
  induction hq with
  | refl => decide
  | step hn ih =>
    rename_i n
    have lower := Nat.mul_le_mul_right n hn
    rw [Nat.pow_two] at ih ⊢
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    have : 4 ≤ n := hn
    omega

private theorem labels_bound (hq : 1024 ≤ q) (hm : m = q^2/4) :
    q*(q-1)^(5*m) ≤ q^(5*m-1) := by
  have hs : q ≤ q^2 := Nat.le_pow (by decide)
  have len : q^2 ≤ 5*m := by omega
  have first : (q-1)^(q^2) * (q*q) ≤ q^(q^2) := by
    rw [← Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (square_le_power (q := q) (by omega)))
    rw [Nat.pow_two, Nat.pow_mul, ← Nat.mul_pow, Nat.pow_mul q q q]
    exact Nat.pow_le_pow_left (half_pow (by omega)) _
  have all : (q-1)^(5*m) * (q*q) ≤ q^(5*m) := by
    have e := Nat.mul_le_mul_left ((q-1)^(5*m-q^2)) first
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel len] at e
    refine Nat.le_trans e ?_
    have extra := Nat.pow_le_pow_left (show q-1 ≤ q by omega) (5*m-q^2)
    have h := Nat.mul_le_mul_right (q^(q^2)) extra
    rw [← Nat.pow_add, Nat.sub_add_cancel len] at h
    exact h
  apply Nat.le_of_mul_le_mul_right (c := q) _ (by omega)
  rw [Nat.mul_comm q _, Nat.mul_assoc, ← Nat.pow_succ, show (5*m-1).succ = 5*m by omega]
  exact all

private theorem repeated_bound (hq : 1024 ≤ q) (hm : m = q^2/4) :
    m*q*q^(5*(m-1)) + (m+1)*m*5*q^(5*(m-1)) ≤ q^(5*m-1) := by
  have hs : q ≤ q^2 := Nat.le_pow (by decide)
  have coeff : m*q + (m+1)*m*5 ≤ q^4 := by
    rw [Nat.mul_comm (m+1) m, Nat.mul_assoc, ← Nat.mul_add]
    have first := Nat.mul_le_mul_left m (show q+(m+1)*5 ≤ 4*q^2 by omega)
    rw [← Nat.mul_assoc] at first
    apply Nat.le_trans first
    rw [show q^4 = q^2 * q^2 by rw [← Nat.pow_add]]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← Nat.add_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ coeff)
  rw [← Nat.pow_add, show 4 + 5*(m-1) = 5*m-1 by omega]
  exact Nat.le_refl _

/-- At most a fraction 2/q of all lists have a constant word, a repeated
rotation (including the initial word), or a missing label. -/
theorem bad_count {q : Nat} (hq : 1024 ≤ q) :
    AtMost (fun z : Trace q (q^2/4) => Bad hq z) (2*q^(5*(q^2/4)-1)) := by
  let m := q^2/4
  have a := ((constants q m).union (collisions hq m)).mono (repeated_bound hq rfl)
  have b := (misses q m).mono (labels_bound hq rfl)
  rw [Nat.two_mul]
  apply (a.union b).sub
  intro z h
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

end CA.Typical
