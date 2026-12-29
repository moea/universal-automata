import QueueTransfer

/-! A finite horizontal colouring of a Rule 54 encoding. At each tick a
column uses a table of truth tables on three source bits. The detector
only reads odd columns at times divisible by four. -/
namespace CA.Weak.Staggered
open CA.Strip54 Detector

structure Code where
  w : Nat
  h : Nat
  mixed : Bool
  even : List (List Nat)
  odd : List (List Nat)

/-- Columns are in order of x mod w. Rows start at y = 0.
The index in each eight-bit truth table is 4*l + 2*a + b. -/
def pixel (s : Code) (p : Bool) (x y : Int) (l a b : Bool) : Bool :=
  let table := if p then s.odd else s.even
  let col := table.getD (x % s.w).toNat []
  (col.getD (y % s.h).toNat 0).testBit (4*l.toNat + 2*a.toNat + b.toNat)

def paint (s : Code) (p : Bool) (row : Int → Bool) : Config Bool :=
  fun x y => pixel s p x y (row (x-1)) (row x) (row (x+1))

def target (s : Code) (b : Bool) := if s.mixed then !b else b

def good (s : Code) (n : Nat) : Prop :=
  0 < s.w ∧ 0 < s.h ∧
  (∀ i ∈ List.range s.w, ∀ l a b,
    pixel s false (4*(i:Int)+3) 0 l a b = a ∧
    pixel s false (4*(i:Int)+1) 0 l a b = target s a) ∧
  ∀ x ∈ List.range s.w, ∀ y ∈ List.range s.h, ∀ p w l a b r : Bool,
    (Rule.ofNat n).next (pixel s p x y l a b) (pixel s p x (↑y-1) l a b)
      (pixel s p (↑x+1) y a b r) (pixel s p x (↑y+1) l a b) (pixel s p (↑x-1) y w l a) =
    pixel s (!p) x y (local54 w l a) (local54 l a b) (local54 a b r)

instance (s : Code) (n : Nat) : Decidable (good s n) := by unfold good; infer_instance

variable {s : Code} {n : Nat}

private theorem reduce (x : Int) {w : Nat} (h : 0 < w) :
    (x % w).toNat ∈ List.range w ∧ ((x % w).toNat : Int) = x % w := by
  have hw : 0 < (w : Int) := by omega
  have lo := Int.emod_nonneg x (show (w : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x hw
  exact ⟨List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩

theorem step (h : good s n) (p : Bool) (row : Int → Bool) :
    (Rule.ofNat n).ca.step (paint s p row) = paint s (!p) (step54 row) := by
  funext x y
  rw [Rule.step_eq]
  obtain ⟨hx,ex⟩ := reduce x h.1
  obtain ⟨hy,ey⟩ := reduce y h.2.1
  have e := h.2.2.2 _ hx _ hy p (row (x-1-1)) (row (x-1)) (row x) (row (x+1)) (row (x+1+1))
  simp only [ex,ey,pixel,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod] at e
  simp only [paint,step54,Int.sub_add_cancel,Int.add_sub_cancel]
  exact e

theorem even_steps (h : good s n) (row : Int → Bool) (t : Nat) :
    iter (Rule.ofNat n).ca.step (2*t) (paint s false row) =
      paint s false (iter step54 (2*t) row) :=
  Periodic.alternate (E := paint s) (step h) row t

private theorem mod4 (i w d : Int) :
    (4 * (i % w) + d) % w = (4 * i + d) % w := by
  have e : (4 * (i % w)) % w = (4 * i) % w := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [← Int.emod_add_emod, e, Int.emod_add_emod]

theorem sample (h : good s n) (row : Int → Bool) (t : Nat) (i : Int) :
    let run := iter (Rule.ofNat n).ca.step (4*t) (paint s false row)
    let src := Rule54.steps (4*t) row
    run (4*i+3) 0 = src (4*i+3) ∧ run (4*i+1) 0 = target s (src (4*i+1)) := by
  rw [show 4*t = 2*(2*t) by omega, even_steps h, same]
  obtain ⟨hi,ei⟩ := reduce i h.1
  have e := h.2.2.1 _ hi
  simp only [pixel,ei,mod4] at e
  exact ⟨(e _ _ _).1,(e _ _ _).2⟩

/-- The first probe reads the source bit at residue 3 modulo 4.
Both secondary probes read residue 1, possibly complemented. -/
theorem realizes (h : good s n) : QueueRealizes (Rule.ofNat n) (paint s false) := by
  have hw : 0 < (s.w : Int) := by exact_mod_cast h.1
  have hh : 0 < (s.h : Int) := by exact_mod_cast h.2.1
  let u : Stamp := ⟨1,s.h,by decide,hh,false,.repeatAll,s.w,hw,
    fun l a b i _ y => pixel s false i y l a b⟩
  have layout (row : Int → Bool) : u.paint row = paint s false row := by
    funext x y
    simp only [Stamp.paint,u,level,residue,Int.ediv_one,Bool.false_eq_true,ite_false,
      paint,pixel,Int.emod_emod]
  refine ⟨u, probes 1 4 (by decide) 0 false (target s false), layout,
    ⟨rfl,gap_injective 1 (by decide)⟩, ?_⟩
  intro z
  rw [probe_hit]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  have at0 (u : Int → Bool) (t : Nat) (j : Int) := (sample h u t j).1
  have at1 (u : Int → Bool) (t : Nat) (j : Int) :
      iter (Rule.ofNat n).ca.step (4*t) (paint s false u) (4*j+3+644346) 0 =
        target s (Rule54.steps (4*t) u (4*j+3+644346)) := by
    rw [show 4*j+3+644346 = 4*(j+161087)+1 by omega]
    exact (sample h u t _).2
  have at2 (u : Int → Bool) (t : Nat) (j : Int) :
      iter (Rule.ofNat n).ca.step (4*t) (paint s false u) (4*j+3+684330) 0 =
        target s (Rule54.steps (4*t) u (4*j+3+684330)) := by
    rw [show 4*j+3+684330 = 4*(j+171083)+1 by omega]
    exact (sample h u t _).2
  have eq (x y : Bool) : target s x = target s y ↔ x = y := by
    unfold target
    cases s.mixed <;> cases x <;> cases y <;> decide
  simp only [Int.one_mul,point,three,at0,at1,at2,eq,
    compiled,same_cycle,Rule54Lean.Stations.bit,Rule54Lean.Layout.bit]

theorem universal (h : good s n) : Universal (Rule.ofNat n) :=
  (realizes h).universal

end CA.Weak.Staggered
