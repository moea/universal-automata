/- The four tile kinds used in Section 6 and the clock on the directed streets. -/
import Universal.CrossingBlocks

namespace CA.FourStreets

inductive Part where
  | cross | fork | test | join
deriving DecidableEq

def includePart : Part → Full
  | .cross => .cross
  | .fork => .forkA
  | .test => .andA
  | .join => .joinA

def out : Kinds Part := fun k => Full.out (includePart k)

theorem table (a b : Bool) :
    out .cross a b = (a,b) ∧ out .fork a b = (a,a) ∧
    out .test a b = (a && b,b) ∧ out .join a b = (a || b,false) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- To discard a bit, use a test when it is main and a fork otherwise.
theorem discard (s : Bool) :
    out .test s false = (false,false) ∧ out .fork false s = (false,false) := by
  cases s <;> decide

def liftTile (t : Tile Part) : Tile Full := ⟨includePart t.kind, t.h, t.v⟩
def liftQuad (q : Quad Part) : Quad Full := fun i j => liftTile (q i j)

theorem lift_inj (p q : Quad Part) (e : liftQuad p = liftQuad q) : p = q := by
  funext i j
  have h : liftTile (p i j) = liftTile (q i j) := congrFun (congrFun e i) j
  revert h
  generalize p i j = s
  generalize q i j = t
  obtain ⟨k, a, b⟩ := s
  obtain ⟨l, c, d⟩ := t
  cases k <;> cases l <;> simp [liftTile, includePart]

theorem lift_step (c : Config (Quad Part)) :
    (Street Full.out).step (fun x y => liftQuad (c x y)) =
    fun x y => liftQuad ((Street out).step c x y) := by
  funext x y i j
  cases i <;> cases j <;> rfl

theorem restriction : Runs (Street Full.out).step (Street out).step 1 1 := by
  refine ⟨fun q _ _ => liftQuad q, by decide, by decide, ?_, ?_⟩
  · intro s t h
    exact lift_inj s t (h 0 0 (by decide) (by decide) (by decide) (by decide))
  · intro c
    unfold enc
    simpa [iter] using lift_step c

theorem four_exact : Runs (Street Planar.out).step (Street out).step 13 21 := by
  simpa using blocks13_exact.trans restriction

theorem four_blocks : Simulates (Street Planar.out) (Street out) := four_exact.sim

-- Congruent to x + y + 2xy modulo 4.
def phase (x y : Int) : Int :=
  (x + y + if x % 2 = 1 ∧ y % 2 = 1 then 2 else 0) % 4

def edge (x y u v : Int) : Prop :=
  (u = x + (if y % 2 = 0 then 1 else -1) ∧ v = y) ∨
  (v = y + (if x % 2 = 0 then 1 else -1) ∧ u = x)

theorem tick (x y u v : Int) (e : edge x y u v) :
    phase u v = (phase x y + 1) % 4 := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold phase <;> (repeat' first | split) <;> omega

inductive Walk (x y : Int) : Int → Int → Nat → Prop where
  | start : Walk x y x y 0
  | step {u v a b : Int} {k : Nat} : Walk x y u v k → edge u v a b → Walk x y a b (k+1)

theorem elapsed {x y u v : Int} {k : Nat} (w : Walk x y u v k) :
    phase u v = (phase x y + k) % 4 := by
  induction w with
  | start => unfold phase; omega
  | step _ e ih => rw [tick _ _ _ _ e, ih]; omega

theorem multiple_four {x y u v : Int} {k : Nat} (w : Walk x y u v k)
    (h : phase x y = phase u v) : k % 4 = 0 := by
  have a := elapsed w
  omega

#print axioms four_blocks
#print axioms multiple_four
end CA.FourStreets

namespace CA.Clock

/-- Group adjacent pairs in both directions to return to CA cells. -/
theorem quad_runs {S K : Type} {f : Kinds K} {B : Config S → Config S} {m : Int} {g : Nat}
    (h : Runs (streetStep f) B (2*m) g) : Runs (Street f).step B m g := by
  obtain ⟨p,hw,hg,hi,hs⟩ := h
  let φ : S → Int → Int → Quad K := fun z i j a b => p z (2*i+if a then 1 else 0) (2*j+if b then 1 else 0)
  have key : ∀ c, quads (enc (2*m) p c) = enc m φ c := by
    intro c; funext x y a b
    have aux (i : Int) (u : Bool) :
        (2*i+if u then 1 else 0) / (2*m) = i/m ∧
        (2*i+if u then 1 else 0) % (2*m) = 2*(i%m)+(if u then 1 else 0) := by
      have := Int.emod_add_mul_ediv i m
      have := Int.emod_lt_of_pos i (show 0 < m by omega)
      have := Int.emod_nonneg i (show m ≠ 0 by omega)
      refine (Int.ediv_emod_unique (by omega)).2 ?_
      rw [Int.mul_assoc]
      cases u <;> simp <;> omega
    simp only [quads,enc,φ,(aux x a).1,(aux y b).1,(aux x a).2,(aux y b).2]
  refine ⟨φ,by omega,hg,?_,?_⟩
  · intro s t e
    apply hi; intro i j il iu jl ju
    have eq := congrFun (congrFun (e (i/2) (j/2) (by omega) (by omega) (by omega) (by omega)) (oddB i)) (oddB j)
    have recov (x : Int) : 2*(x/2)+(if oddB x then 1 else 0) = x := by unfold oddB; split <;> simp_all only [beq_iff_eq] <;> omega
    simpa only [φ,recov] using eq
  · intro c
    have run (n : Nat) (u : Config (Tile K)) :
        iter (Street f).step n (quads u) = quads (iter (streetStep f) n u) := by
      induction n generalizing u with
      | zero => rfl
      | succ n ih => rw [iter, iter,quads_step,ih]
    rw [← key,run,hs,key]
end CA.Clock
