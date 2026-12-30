import Universal.Plane
import Universal.BalancedCost
import Universal.BalancedSpec

/-! The two row sets of the balanced lookup. The first two digits of either
row identify neighbours. The last digit of A and the third digit of B split
the centre state into quotient and remainder. The last digit of B chooses
one output rail. -/

namespace CA.Balanced

variable {q : Nat}

private def row (x y : Fin q) (rest : Nat) := x.val + q * (y.val + q * rest)

private theorem row_lt (x y : Fin q) {rest size : Nat} (hr : rest < size) :
    row x y rest < q * q * size := by
  rw [Nat.mul_assoc]
  exact code_step x _ _ (code_step y _ _ hr)

private theorem unpack (hq : 0 < q) (x y : Fin q) (t : Nat) :
    dg q hq 0 (row x y t) = x ∧ dg q hq 1 (row x y t) = y ∧ row x y t / q / q = t := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩ <;>
    simp only [dg, row, (dig_succ _ _).1, (dig_succ _ _).2]

private theorem repack (hq : 0 < q) (r : Nat) :
    row (dg q hq 0 r) (dg q hq 1 r) (r / q / q) = r := by
  simp only [dg, row, Nat.mod_add_div]

private theorem sameDigit {i j : Fin q} (h : (i.val : Int) = (j.val : Int)) : i = j :=
  Fin.ext (by omega)

/-- Rails 2i and 2i+1 carry bit i in dual rail form. The final rail
starts every candidate decoder row. -/
def rail (q : Nat) (z c : Int) : Int :=
  if c = ((2 * k q : Nat) : Int) ∨
      z.toNat.testBit (c.toNat / 2) = decide (c.toNat % 2 = 1) then 1 else 0

private theorem distinguishing_rail (hq : 2 ≤ q) (x z : Int)
    (hx : 0 ≤ x) (hx' : x < q) (hz : 0 ≤ z) (hz' : z < q) (hne : z ≠ x) :
    ∃ c : Int, 0 ≤ c ∧ c < ((2 * k q : Nat) : Int) ∧ rail q x c = 1 ∧ rail q z c ≠ 1 := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (show x.toNat ≠ z.toNat by omega)
  have hi' : i < k q := by
    apply Nat.lt_of_not_le
    intro h
    have hpow := Nat.le_trans (states_le_pow hq)
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    exact hi ((Nat.testBit_lt_two_pow (by omega)).trans (Nat.testBit_lt_two_pow (by omega)).symm)
  let c : Int := 2 * i + if x.toNat.testBit i then 1 else 0
  have hc : c < ((2 * k q : Nat) : Int) := by unfold c; split <;> omega
  have hc0 : 0 ≤ c := by unfold c; split <;> omega
  have hd : c.toNat / 2 = i := by unfold c; split <;> omega
  have he : decide (c.toNat % 2 = 1) = x.toNat.testBit i := by
    unfold c
    cases x.toNat.testBit i <;> simp <;> omega
  exact ⟨c, hc0, hc, by simp [rail, hd, he], by simp [rail, hd, he, Ne.symm hi]; omega⟩

/-- Scanning from the right, a decoder pulse stops at the largest lit
rail that disagrees with its candidate. If there is none it reaches Z. -/
private def lastVeto (q : Nat) (x z : Int) : Nat → Int
  | 0 => -1
  | i + 1 =>
    if rail q x i = 1 ∧ rail q z i ≠ 1 then i else lastVeto q x z i

private theorem lastVeto_spec (q : Nat) (x z : Int) (s : Nat) :
    let v := lastVeto q x z s;
    -1 ≤ v ∧ v < (s : Int) ∧
    (0 ≤ v → rail q x v = 1 ∧ rail q z v ≠ 1) ∧
    ∀ c : Int, 0 ≤ c → c < (s : Int) → rail q x c = 1 → rail q z c ≠ 1 → c ≤ v := by
  induction s with
  | zero => simp only [lastVeto]; refine ⟨by omega, by omega, by omega, ?_⟩; intros; omega
  | succ i ih =>
    dsimp only [lastVeto]
    split
    · exact ⟨by omega, by omega, fun _ => by assumption, by intros; omega⟩
    · rename_i hh
      refine ⟨ih.1, by omega, ih.2.2.1, ?_⟩
      intro c hc hc' h1 h2
      have : c ≠ (i : Int) := fun h => hh (h ▸ And.intro h1 h2)
      exact ih.2.2.2 c hc (by omega) h1 h2

private theorem decode_iff (hq : 2 ≤ q) (x z : Int)
    (hx : 0 ≤ x) (hx' : x < q) (hz : 0 ≤ z) (hz' : z < q) :
    lastVeto q x z (2 * k q) = -1 ↔ z = x := by
  have hv := lastVeto_spec q x z (2 * k q)
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hne
    obtain ⟨c, hc, hc', h1, h2⟩ := distinguishing_rail hq x z hx hx' hz hz' hne
    have := hv.2.2.2 c hc hc' h1 h2
    omega
  · intro he; subst z
    have no := hv.2.2.1
    omega

def geometry (q : Nat) : WaveGeometry where
  n := q
  A := (q * q * m q : Nat)
  N := (q * q * n q * C q : Nat)
  M := M q
  K := (2 * k q : Nat)

variable (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q → Fin q → Fin q → Fin q)

/-- Some pairs of centre digits can encode a value outside the alphabet.
Reduction modulo q fills these unused entries. -/
private def centre (r j : Nat) : Fin q :=
  ⟨(n q * (r / q / q) + j / q / q % n q) % q, Nat.mod_lt _ (by omega)⟩

/-- Compile the table of a von Neumann rule in centre, west, east,
north, south order. The label at (j,r) tests the output rail of row j. -/
def programOf : WaveProgram where
  toWaveGeometry := geometry q
  aW r := (dg q (by omega) 0 r.toNat).val
  aO r := (r.toNat / q / q : Nat)
  aN r := (dg q (by omega) 1 r.toNat).val
  hi i := (i.toNat / n q : Nat)
  lo i := (i.toNat % n q : Nat)
  label j r := rail q (f (centre hq r.toNat j.toNat)
    (dg q (by omega) 0 r.toNat) (dg q (by omega) 0 j.toNat)
    (dg q (by omega) 1 r.toNat) (dg q (by omega) 1 j.toNat)).val (j.toNat / q / q / n q : Nat)
  bE j := (dg q (by omega) 0 j.toNat).val
  bS j := (dg q (by omega) 1 j.toNat).val
  bO j := (j.toNat / q / q % n q : Nat)
  F j := (j.toNat / q / q / n q : Nat)
  rail := rail q

variable (o w e u d : Fin q)

private def indexA := row w u (o.val / n q)
private def indexB (c : Nat) := row e d (o.val % n q + n q * c)

/-- Predicted signals for one neighbourhood. The physical tile choices
use only the program, which is independent of this neighbourhood. -/
def envOf : Env where
  toWaveProgram := programOf hq f
  zO := o.val
  zW := w.val
  zE := e.val
  zN := u.val
  zS := d.val
  z' := (f o w e u d).val
  rhoA := indexA o w u
  rhoB c := indexB o e d c.toNat
  stop z := lastVeto q (f o w e u d).val z (2 * k q)

include hq in
private theorem indexA_lt : indexA o w u < q * q * m q := by
  apply row_lt
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  exact Nat.lt_of_lt_of_le o.isLt (q_le_mul hq)

include hq in
private theorem indexB_lt (c : Nat) (hc : c < C q) : indexB o e d c < q * q * n q * C q := by
  rw [Nat.mul_assoc (q * q)]
  exact row_lt e d (code_step ⟨o.val % n q, Nat.mod_lt _ (n_pos hq)⟩ c _ hc)

include hq in
private theorem unpackB (c : Nat) :
    let j := indexB o e d c
    dg q (by omega) 0 j = e ∧ dg q (by omega) 1 j = d ∧ j / q / q % n q = o.val % n q ∧
      j / q / q / n q = c := by
  obtain ⟨he, hd, hr⟩ := unpack (by omega) e d (o.val % n q + n q * c)
  have hl := dig_succ (n := n q) ⟨o.val % n q, Nat.mod_lt _ (n_pos hq)⟩ c
  exact ⟨he, hd, by unfold indexB; rw [hr]; exact hl⟩

include hq in
private theorem matchA (r : Nat) :
    dg q (by omega) 0 r = w ∧ r / q / q = o.val / n q ∧ dg q (by omega) 1 r = u ↔
    r = indexA o w u := by
  constructor
  · intro ⟨hw, ho, hu⟩
    have hr := repack (show 0 < q by omega) r
    rw [hw, hu, ho] at hr
    exact hr.symm
  · rintro rfl
    obtain ⟨hw, hu, ho⟩ := unpack (by omega) w u (o.val / n q)
    exact ⟨hw, ho, hu⟩

include hq in
private theorem matchB (j : Nat) :
    dg q (by omega) 0 j = e ∧ dg q (by omega) 1 j = d ∧ j / q / q % n q = o.val % n q ↔
    j = indexB o e d (j / q / q / n q) := by
  constructor
  · intro ⟨he, hd, ho⟩
    have hr := repack (show 0 < q by omega) j
    rw [he, hd] at hr
    unfold indexB
    rw [← ho, Nat.mod_add_div, hr]
  · intro hj
    obtain ⟨he, hd, ho, _⟩ := unpackB hq o e d (j / q / q / n q)
    rw [← hj] at he hd ho
    exact ⟨he, hd, ho⟩

private theorem label_eq (c : Nat) :
    (programOf hq f).label (indexB o e d c) (indexA o w u) =
      rail q (f o w e u d).val c := by
  obtain ⟨he, hd, ho, hc⟩ := unpackB hq o e d c
  obtain ⟨hw, hu, hr⟩ := unpack (by omega) w u (o.val / n q)
  have hcentre : centre hq (indexA o w u) (indexB o e d c) = o := by
    apply Fin.ext
    simp only [centre, indexA, ho, hr, Nat.div_add_mod, Nat.mod_eq_of_lt o.isLt]
  unfold indexA at hcentre
  simp only [programOf, Int.toNat_natCast, hcentre, he, hd, hc, indexA, hw, hu]

/-- The selected A row and each selected B row agree on the two
centre digits. Exactly the decoder row of the true output survives. -/
theorem envOf_ok : (envOf hq f o w e u d).Ok where
  states := by
    have := indexA_lt hq o w u
    have := k_lt hq
    simp only [envOf, programOf, geometry, M]
    omega
  rowA r h0 _ := by
    simp only [envOf, programOf, geometry, Int.toNat_natCast]
    refine ⟨by omega, ?_⟩
    have a := matchA hq o w u r.toNat
    constructor
    · intro ⟨hw, ho, hu⟩
      have := a.mp ⟨sameDigit hw, by omega, sameDigit hu⟩
      omega
    · intro hr
      obtain ⟨hw, ho, hu⟩ := a.mpr (by omega)
      rw [hw, ho, hu]
      exact ⟨rfl, rfl, rfl⟩
  rowB j h0 h1 := by
    have hc : j.toNat / q / q / n q < C q := by
      have h : j.toNat < q * q * n q * C q := by
        simp only [envOf, programOf, geometry] at h1
        omega
      simp only [Nat.mul_assoc] at h
      exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h))
    refine ⟨?_, ?_⟩
    · simp only [envOf, programOf, geometry]
      unfold C at hc
      exact ⟨by omega, by omega, Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ hc)⟩
    · let c := j.toNat / q / q / n q
      have hb := matchB hq o e d j.toNat
      change (programOf hq f).label j (indexA o w u) = 1 ∧
        ((dg q (by omega) 0 j.toNat).val : Int) = e.val ∧
        ((dg q (by omega) 1 j.toNat).val : Int) = d.val ∧
        ((j.toNat / q / q % n q : Nat) : Int) = (o.val : Int).toNat % n q ↔
        j = (indexB o e d (c : Int).toNat : Int) ∧ rail q (f o w e u d).val c = 1
      rw [Int.toNat_natCast, Int.toNat_natCast]
      constructor
      · intro ⟨hl, he, hd, ho⟩
        have h : j.toNat = indexB o e d c := hb.mp ⟨sameDigit he, sameDigit hd, by omega⟩
        have hj : j = (indexB o e d c : Int) := by omega
        rw [hj, label_eq] at hl
        exact ⟨hj, hl⟩
      · intro ⟨hj, hl⟩
        obtain ⟨he, hd, ho⟩ := hb.mpr ((congrArg Int.toNat hj).trans (Int.toNat_natCast _))
        rw [he, hd, ho, hj, label_eq]
        exact ⟨hl, rfl, rfl, rfl⟩
  selected c h0 h1 := by
    simp only [envOf, programOf, geometry] at h1
    have := indexB_lt hq o e d c.toNat (by unfold C; omega)
    have hc := (unpackB hq o e d c.toNat).2.2.2
    simp only [envOf, programOf, geometry, Int.toNat_natCast, hc]
    omega
  start := by simp [envOf, programOf, geometry, rail]
  decode z hz hz' := by
    have hv := lastVeto_spec q (f o w e u d).val z (2 * k q)
    exact ⟨hv.1, hv.2.1, decode_iff hq _ _ (by omega) (by omega) hz hz'⟩
  veto z c _ _ hc hc' := by
    have hv := lastVeto_spec q (f o w e u d).val z (2 * k q)
    refine ⟨?_, hv.2.2.2 c hc hc'⟩
    intro h
    subst c
    exact hv.2.2.1 hc

#print axioms envOf_ok

end CA.Balanced
