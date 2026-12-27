import Periodic

/-! A vertical period is a list of eight-bit truth tables on triples l,a,b
of consecutive source bits, indexed by 4*l+2*a+b. Repeating a four-bit
table twice drops the dependence on l. Then 12 reads the current bit,
10 reads the next, and 5 reads its complement. Table 50 tests !a && (l || b). -/
namespace Detector.Window
open CA CA.Strip54

structure Code where
  even : List Nat
  odd : List Nat

def fixed (xs : List Nat) : Code := ⟨xs.map (17 * ·), xs.map (17 * ·)⟩
def blink (xs : List Nat) : Code := ⟨xs.map (17 * ·), xs.map (fun x => 255 - 17*x)⟩

def batch (s : Code) (ns : List Nat) := ns.map (fun n => (n,s))

def cert : List (Nat × Code) :=
  batch (fixed [12,10]) [114,118,122,126,370,374,378,382,626,630,882,886] ++
  batch (fixed [12,12,10,10]) [150,158,182,190,214,222,246,254,662,694,726,758] ++
  batch (fixed [12,0,12,10,0,10]) [86,598,2134,2166,2646,2678] ++
  batch (fixed [12,15,12,5,0,5]) [2614] ++
  batch (blink [12,15,12,5,0,5]) [1417,1449,1481] ++
  batch ⟨[204,50,255,255,0], [204,50,255,255,0]⟩ [3156]

def pixel (s : Code) (p l a b : Bool) (y : Int) : Bool :=
  let table := if p then s.odd else s.even
  (table.getD (y % s.even.length).toNat 0).testBit (4*l.toNat + 2*a.toNat + b.toNat)

def paint (s : Code) (p : Bool) (row : Int → Bool) : Config Bool :=
  fun x y => pixel s p (row (x-1)) (row x) (row (x+1)) y

def good (s : Code) (n : Nat) : Prop :=
  0 < s.even.length ∧ (∀ l a b, pixel s false l a b 0 = a) ∧
    ∀ y ∈ List.range s.even.length, ∀ p w l a b r : Bool,
    (Rule.ofNat n).next (pixel s p l a b y) (pixel s p l a b (↑y-1)) (pixel s p a b r y)
      (pixel s p l a b (↑y+1)) (pixel s p w l a y) =
    pixel s (!p) (local54 w l a) (local54 l a b) (local54 a b r) y

instance (s : Code) (n : Nat) : Decidable (good s n) := by unfold good; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : ∀ z ∈ cert, good z.2 z.1 := by decide +kernel

variable {s : Code} {n : Nat}

theorem step (h : good s n) (p : Bool) (row : Int → Bool) :
    (Rule.ofNat n).ca.step (paint s p row) = paint s (!p) (step54 row) := by
  funext x y
  rw [Rule.step_eq]
  have pos : 0 < (s.even.length : Int) := by exact_mod_cast h.1
  have lo := Int.emod_nonneg y (show (s.even.length : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos y pos
  have e := h.2.2 (y % s.even.length).toNat (List.mem_range.mpr (by omega))
    p (row (x-1-1)) (row (x-1)) (row x) (row (x+1)) (row (x+1+1))
  simp only [Int.toNat_of_nonneg lo,pixel,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod] at e
  simp only [paint,step54,Int.sub_add_cancel,Int.add_sub_cancel]
  exact e

theorem even_steps (h : good s n) (row : Int → Bool) (t : Nat) :
    iter (Rule.ofNat n).ca.step (2*t) (paint s false row) =
      paint s false (iter step54 (2*t) row) :=
  Periodic.alternate (E := paint s) (step h) row t

theorem sample (h : good s n) (row : Int → Bool) (t : Nat) (x : Int) :
    iter (Rule.ofNat n).ca.step (4*t) (paint s false row) x 0 = Rule54.steps (4*t) row x := by
  rw [show 4*t = 2*(2*t) by omega, even_steps h, same]
  exact h.2.1 _ _ _

def allRules := Periodic.allRules ++ cert.map Prod.fst

end Detector.Window
