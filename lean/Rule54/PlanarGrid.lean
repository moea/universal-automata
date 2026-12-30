import PlanarSource
import QueueTransfer

/-! Affine transport of the three horizontal sites in the planar source.
The two secondary samples may be inverted independently of the first.
A negative horizontal scale accommodates the reflected circuit rows. -/
namespace CA.Weak.PlanarRows

def Exterior (f : Rule54.Row → Config Bool) : Prop :=
  ∃ lo hi : Int, ∀ (a b : Rule54.Row) (x y : Int), y < lo ∨ hi < y → f a x y = f b x y

def GridRead (r : Rule) (f : Rule54.Row → Config Bool) : Prop :=
  ∃ t : Test, t.Three ∧ ∀ a, PlanarSource.Grid a ↔ t.onGrid r (f a)

variable {r : Rule} {f : Rule54.Row → Config Bool}

private def spacing : Int := PlanarSource.origin 0 - PlanarSource.origin 1

private theorem affine (j : Int) :
    PlanarSource.origin j = PlanarSource.origin 0 - spacing*j := by
  unfold spacing PlanarSource.origin
  omega

private theorem residues (i : Int) (j : Fin 3) :
    (PlanarSource.origin i+gap j)%2 = 1 ∧
    ((PlanarSource.origin i+gap j)%4 = 3 ↔ j.val = 0) := by
  unfold PlanarSource.origin gap
  split
  · omega
  · split <;> omega

/-- Reading all odd columns at times divisible by four suffices. The first
column is 3 modulo 4 and the other two are 1 modulo 4. -/
theorem rescale {m x y sx sy : Int} {g d : Nat} {b c : Bool}
    (hm : m ≠ 0) (hd : d < g)
    (read : ∀ (a : Rule54.Row) (k : Nat) (i : Int), i%2 = 1 →
      (iter r.ca.step (g*k+d) (f a) (x+m*i+sx*k) (y+sy*k) =
        (if i%4 = 3 then b else c) ↔ Rule54.steps (4*k) a i = false)) :
    GridRead r f := by
  let t : Test := ⟨x+m*PlanarSource.origin 0,y,-(m*spacing),sx,sy,g,d,hd,3,
    fun j => m*gap j,fun j => if j.val = 0 then b else c⟩
  refine ⟨t,⟨rfl,gap_injective m hm⟩,fun a => ?_⟩
  have pos (k : Nat) (i : Int) (j : Fin 3) :
      t.x+t.dx*i+t.sx*k+t.offset j = x+m*(PlanarSource.origin i+gap j)+sx*k := by
    simp only [t,affine i,Int.mul_add,Int.mul_sub,Int.neg_mul,Int.mul_assoc]
    omega
  have obs (k : Nat) (i : Int) (j : Fin 3) :
      iter r.ca.step (t.g*k+t.d) (f a) (t.x+t.dx*i+t.sx*k+t.offset j) (t.y+t.sy*k) =
        t.color j ↔ Rule54.steps (4*k) a (PlanarSource.origin i+gap j) = false := by
    obtain ⟨odd,res⟩ := residues i j
    have col : t.color j = if (PlanarSource.origin i+gap j)%4 = 3 then b else c := by
      simp only [t,res]
    rw [pos,col]
    exact read _ _ _ odd
  rw [← Test.hit_iff_grid]
  simp only [Test.hit,obs]
  change _ ↔ ∃ (k : Nat) (i : Int), ∀ j : Fin 3,
    Rule54.steps (4*k) a (PlanarSource.origin i+gap j) = false
  simp only [three_probes,show gap 0 = 0 from rfl,Int.add_zero]
  rfl

end CA.Weak.PlanarRows
