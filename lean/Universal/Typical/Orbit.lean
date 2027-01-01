import Universal.BlockLower

/-! Five-site periodic planes for the finite counting argument.
The residue x + 2y mod 5 gives all five labels of a cross once each. -/
namespace CA.Typical
open BlockLower

abbrev Word (q : Nat) := Fin 5 → Fin q

variable {q : Nat}

/-- Centre, west, east, north, south in residue coordinates. -/
private def offset (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 3
  | _ => 2

def rotate (z : Word q) (r : Fin 5) : Word q := fun i => z (r+i)
def query (z : Word q) (i : Fin 5) : Word q := fun j => z (i + offset j)
def read (f : Table q q) (v : Word q) : Fin q := f (v 0) (v 1) (v 2) (v 3) (v 4)
def step (f : Table q q) (z : Word q) : Word q := fun i => read f (query z i)

def initial (hq : 1024 ≤ q) : Word q := fun i => ⟨if i.val = 4 then 1 else 0, by split <;> omega⟩

def traj (hq : 1024 ≤ q) (f : Table q q) : Nat → Word q
  | 0 => initial hq
  | n+1 => step f (traj hq f n)

theorem traj_zero (hq : 1024 ≤ q) (f : Table q q) : traj hq f 0 = initial hq := rfl
theorem traj_succ (hq : 1024 ≤ q) (f : Table q q) (n : Nat) :
    traj hq f (n+1) = step f (traj hq f n) := rfl

theorem initial_nonconstant (hq : 1024 ≤ q) (a : Fin q) : initial hq ≠ fun _ => a := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val ((congrFun h 0).trans (congrFun h 4).symm))

private theorem query_diff {z z' : Word q} {i j : Fin 5} (h : query z i = query z' j) :
    z' = rotate z (i-j) := by
  funext k
  have reindex : ∀ a b c : Fin 5, ∃ t, b + offset t = c ∧ a + offset t = (a-b)+c := by
    decide
  obtain ⟨t, ht, ht'⟩ := reindex i j k
  have e := congrFun h t
  unfold query at e
  rw [ht, ht'] at e
  exact e.symm

theorem query_rotate {z z' : Word q} {i j : Fin 5} (h : query z i = query z' j) :
    ∃ r : Fin 5, z' = rotate z r :=
  ⟨i-j,query_diff h⟩

/-- Every nonzero displacement generates all five residues. -/
theorem query_self {z : Word q} {i j : Fin 5} (h : query z i = query z j) :
    i = j ∨ ∃ a : Fin q, z = fun _ => a := by
  by_cases eq : i = j
  · exact .inl eq
  right
  refine ⟨z 0, ?_⟩
  funext k
  let d := i-j
  have e (a : Fin 5) : z (d+a) = z a := (congrFun (query_diff h) a).symm
  have all : ∀ a b t : Fin 5, a ≠ b → let r := a-b
    t = 0 ∨ t = r+0 ∨ t = r+(r+0) ∨ t = r+(r+(r+0)) ∨ t = r+(r+(r+(r+0))) := by decide
  change z k = z 0
  rcases all i j k eq with h0 | h1 | h2 | h3 | h4 <;> subst k <;> simp only [e, d]

private def residue (x y : Int) : Fin 5 := ⟨((x + 2*y) % 5).toNat, by omega⟩

def plane (z : Word q) : Config (Fin q) := fun x y => z (residue x y)

theorem plane_at (z : Word q) (i : Fin 5) : plane z i.val 0 = z i := by
  have eq : residue i.val 0 = i := by apply Fin.ext; unfold residue; simp; omega
  exact congrArg z eq

theorem plane_inj : Function.Injective (@plane q) := by
  intro z z' h
  funext i
  rw [← plane_at z i, ← plane_at z' i, h]

theorem plane_step (f : Table q q) (z : Word q) :
    (VN f).step (plane z) = plane (step f z) := by
  funext x y
  rw [VN_step]
  unfold plane step read query
  congr 1 <;> apply congrArg z <;> apply Fin.ext <;>
    simp [Fin.val_add, residue, show offset 0 = 0 from rfl, show offset 1 = 4 from rfl,
      show offset 2 = 1 from rfl, show offset 3 = 3 from rfl, show offset 4 = 2 from rfl] <;> omega

theorem step_inj : Function.Injective (@step q) := by
  intro f f' h
  funext c w e n s
  let z : Word q := fun i => match i.val with
    | 0 => c
    | 1 => e
    | 2 => s
    | 3 => n
    | _ => w
  exact congrFun (congrFun h z) 0

/-- Record blocks 0 and 1 and the five blocks of the first image. -/
def labels (hq : 1024 ≤ q) (f : Table q q) (s : Fin 7) : Fin q :=
  if h : s.val < 2 then ⟨s.val, by omega⟩
  else traj hq f 1 ⟨s.val - 2, by omega⟩

private theorem first_label (hq : 1024 ≤ q) (n : Nat) (hn : n ≤ 1) (i : Fin 5) :
    ∃ s, ∀ f : Table q q, labels hq f s = traj hq f n i := by
  by_cases zero : n = 0
  · subst n
    have small : (initial hq i).val < 2 := by
      unfold initial
      simp only
      split <;> decide
    refine ⟨⟨(initial hq i).val, by omega⟩, fun f => ?_⟩
    simp only [labels, dite_eq_left small, traj_zero]
  · have one : n = 1 := by omega
    subst n
    refine ⟨⟨i.val + 2, by omega⟩, fun f => ?_⟩
    simp [labels]
    intro h
    omega

private def corrected (F : Automaton Bool) (g : Nat) (dx dy : Int) (c : Config Bool) :=
  shift dx dy (iter F.step g c)

private theorem commute (F : Automaton Bool) (g g' : Nat) (dx dy dx' dy' : Int)
    (c : Config Bool) :
    corrected F g dx dy (corrected F g' dx' dy' c) =
    corrected F g' dx' dy' (corrected F g dx dy c) := by
  unfold corrected
  rw [iter_shift, iter_shift, ← iter_add, ← iter_add, Nat.add_comm g]
  funext x y
  simp only [shift, Int.add_right_comm x dx dx', Int.add_right_comm y dy dy']

private theorem next_image (hq : 1024 ≤ q) {F : Automaton Bool} {f : Table q q}
    {w dx dy : Int} {g : Nat} {φ : Fin q → Config Bool}
    (hr : ∀ c i j, iter F.step g (enc w φ c) (i+dx) (j+dy) = enc w φ ((VN f).step c) i j)
    (n : Nat) :
    corrected F g dx dy (enc w φ (plane (traj hq f n))) = enc w φ (plane (traj hq f (n+1))) := by
  rw [traj_succ, ← plane_step]
  funext i j
  exact hr _ _ _

/-- Knowledge of the first two encoded frames propagates along the orbit
because the two corrected host maps commute. If the recorded trajectory
visits every symbol, it determines the encoding on the full shift. -/
theorem recover (hq : 1024 ≤ q) {F : Automaton Bool} {f f' : Table q q}
    {w dx dy dx' dy' : Int} {g g' M : Nat} {φ ψ : Fin q → Config Bool}
    (hw : 0 < w)
    (hr : ∀ c i j, iter F.step g (enc w φ c) (i+dx) (j+dy) = enc w φ ((VN f).step c) i j)
    (hr' : ∀ c i j, iter F.step g' (enc w ψ c) (i+dx') (j+dy') = enc w ψ ((VN f').step c) i j)
    (same : ∀ n, n ≤ M → traj hq f n = traj hq f' n)
    (cover : ∀ a : Fin q, ∃ n, n ≤ M ∧ ∃ i, traj hq f n i = a)
    (blocks : ∀ (s : Fin 7) (i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
      φ (labels hq f s) i j = ψ (labels hq f' s) i j) :
    enc w φ = enc w ψ := by
  let X := fun n => enc w φ (plane (traj hq f n))
  let Y := fun n => enc w ψ (plane (traj hq f' n))
  have start (n : Nat) (hn : n ≤ 1) : X n = Y n := by
    funext x y
    obtain ⟨s, hs⟩ := first_label hq n hn (residue (x/w) (y/w))
    unfold X Y enc plane
    rw [← hs f, ← hs f']
    exact blocks s _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hw)
      (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hw)
  let P := corrected F g dx dy
  let Q := corrected F g' dx' dy'
  have px (n : Nat) : P (X n) = X (n+1) := next_image hq hr n
  have qy (n : Nat) : Q (Y n) = Y (n+1) := next_image hq hr' n
  have chain (n : Nat) : X n = Y n ∧ P (X n) = Q (Y n) := by
    induction n with
    | zero =>
      refine ⟨start 0 (by decide), ?_⟩
      rw [px, qy]
      exact start 1 (by decide)
    | succ n ih =>
      rw [← px, ← qy]
      refine ⟨ih.2, ?_⟩
      have pq (c) : P (Q c) = Q (P c) := commute _ _ _ _ _ _ _ _
      rw [ih.2, pq, ← ih.2, ih.1]
  funext c x y
  obtain ⟨n,hn,i,hi⟩ := cover (c (x/w) (y/w))
  have eq : enc w φ (plane (traj hq f n)) = enc w ψ (plane (traj hq f' n)) := (chain n).1
  rw [← same n hn] at eq
  have pixel := congrFun (congrFun eq (x%w + w*i.val)) (y%w + w*0)
  have hx : 0 ≤ x % w := Int.emod_nonneg _ (by omega)
  have hy : 0 ≤ y % w := Int.emod_nonneg _ (by omega)
  have hx' := Int.emod_lt_of_pos x hw
  have hy' := Int.emod_lt_of_pos y hw
  simpa only [enc, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw), Int.add_mul_emod_self_left,
    Int.ediv_eq_zero_of_lt hx hx', Int.ediv_eq_zero_of_lt hy hy', Int.zero_add,
    Int.emod_eq_of_lt hx hx', Int.emod_eq_of_lt hy hy', plane_at, hi] using pixel

end CA.Typical
