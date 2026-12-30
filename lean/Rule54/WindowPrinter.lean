import WindowRectangles
import LogspaceAccess
import AlarmRectanglePrinter

/-! A finite list of rows and indexed access along each row suffice
to print absolute-residue tiles and all of their endpoint tags. -/
namespace CA.Weak.Rectangles.Window
open Detector.Loader InstanceBinary

/-- Query any fixed row at a computed signed horizontal coordinate. -/
def Query (c : Bits → Config Bool) : Prop :=
  ∀ {x : Bits → Nat → Int}, Signed x → ∀ y : Int, TestBit (fun v i => c v (x v i) y)

theorem Query.xor {c c' : Bits → Config Bool} (hc : Query c) (hc' : Query c') :
    Query (fun v x y => c v x y ^^ c' v x y) :=
  fun {_} hx y => (hc hx y).xor (hc' hx y)

private theorem rows {h : Nat} (f : Fin h → Bits → Bits) (hf : ∀ j, Generates (f j)) :
    Generates (fun v => (List.ofFn (fun j => f j v)).flatten) := by
  induction h with
  | zero => exact Generates.fixed []
  | succ h ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (hf 0).append (ih (fun j => f j.succ) (fun j => hf j.succ))

/-- A virtual all-zero word supplies the length to the gamma printer. -/
private theorem gamma_succ {n : Bits → Nat} (hn : Access (fun v _ => n v)) :
    Generates (fun v => gamma (n v + 1)) := by
  simpa only [List.length_ofFn] using
    (Generates.tabulate n (fun _ _ => false) hn (TestBit.const false)).gamma_length

private theorem gamma_pos {n : Bits → Nat} (hn : Access (fun v _ => n v))
    (pos : ∀ v, 0 < n v) : Generates (fun v => gamma (n v)) := by
  have h : Generates (fun v => gamma (n v - 1 + 1)) :=
    gamma_succ (hn.sub (Access.const 1))
  simpa only [Nat.sub_add_cancel (pos _)] using h

private theorem left_tag {n : Bits → Nat} (hn : Access (fun v _ => n v))
    (pos : ∀ v, 0 < n v) : Generates (fun v => endpoint (some (-(n v : Int)))) := by
  have neg (v : Bits) : -(n v : Int) < 0 := by have := pos v; omega
  simpa only [endpoint,neg,decide_true,Int.natAbs_neg,Int.natAbs_natCast] using
    (Generates.fixed [false,true]).append (gamma_succ hn)

private theorem right_tag {n : Bits → Nat} (hn : Access (fun v _ => n v)) :
    Generates (fun v => endpoint (some (n v : Int))) := by
  have pos (v : Bits) : ¬(n v : Int) < 0 := by omega
  simpa only [endpoint,pos,decide_false,Int.natAbs_natCast] using
    (Generates.fixed [false,false]).append (gamma_succ hn)

/-- All rows use the same column map, which may depend on the input.
The row map is fixed with the layout. -/
private theorem rectangle (top bottom : Option Int) (h : Nat) (y : Nat → Int)
    {left right : Bits → Option Int} {w : Bits → Nat} {x : Bits → Nat → Int}
    {c : Bits → Config Bool} (hc : Query c) (hx : Signed x)
    (hw : Access (fun v _ => w v)) (tag : Generates (fun v => gamma (w v)))
    (hl : Generates (fun v => endpoint (left v))) (hr : Generates (fun v => endpoint (right v))) :
    Generates (fun v => (Rectangle.mk (left v) (right v) top bottom
      (tile (c v) (w v) h (x v) y)).bits) := by
  have body := rows (fun j : Fin h => fun v : Bits =>
      List.ofFn (fun i : Fin (w v) => c v (x v i.val) (y j.val)))
    (fun j => Generates.tabulate w _ hw (hc hx (y j.val)))
  exact (((((hl.append hr).append (Generates.fixed (endpoint top))).append
    (Generates.fixed (endpoint bottom))).append tag).append (Generates.fixed (gamma h))).append body

private theorem centered_access {n : Bits → Nat} (hn : Access (fun v _ => n v)) :
    Signed (fun v => centered (n v)) := by
  have positive := Access.index.int
  have negative := positive.sub (hn.int.mul 2)
  have cond := Access.index.lt hn
  constructor
  · apply (cond.select positive.toNat negative.toNat).congr
    intro v i
    simp only [centered,decide_eq_true_eq,Int.mul_comm (n v : Int) 2]
    split <;> rfl
  · apply (cond.select positive.negative negative.negative).congr
    intro v i
    simp only [centered,decide_eq_true_eq,Int.mul_comm (n v : Int) 2]
    split <;> rfl

private theorem central (top bottom : Option Int) (h : Nat) (y : Nat → Int)
    (n : Bits → Nat) {c : Bits → Config Bool} (hn : Access (fun v _ => n v))
    (pos : ∀ v, 0 < n v) (hc : Query c) :
    Generates (fun v => (Rectangle.mk (some (-(n v:Int))) (some (n v:Int)) top bottom
      (tile (c v) (2*n v) h (centered (n v)) y)).bits) := by
  have hw : Access (fun v _ => 2 * n v) :=
    (hn.mul 2).congr (fun _ _ => Nat.mul_comm ..)
  have tag : Generates (fun v => gamma (2 * n v)) :=
    gamma_pos hw (fun v => Nat.mul_pos (by decide) (pos v))
  exact rectangle top bottom h y hc (centered_access hn) hw tag (left_tag hn pos) (right_tag hn)

/-- The single finite rectangle needed for a bitmap of flips. -/
theorem middle (h : Nat) (n : Bits → Nat) {c : Bits → Config Bool}
    (hn : Access (fun v _ => n v)) (pos : ∀ v, 0 < n v) (hc : Query c) :
    Generates (fun v => (Rectangle.mk (some (-(n v:Int))) (some (n v:Int))
      (some (-(h:Int))) (some (h:Int))
      (tile (c v) (2*n v) (2*h) (centered (n v)) (centered h))).bits) :=
  central _ _ _ _ n hn pos hc


/-- In either layout the number of rows per tile is fixed. The tails
are printed on the appropriate sides of the cuts, with identical
absolute residues to the columns they represent. -/
theorem generates (d : Layout) (n : Bits → Nat) {c : Bits → Config Bool}
    (hn : Access (fun v _ => n v)) (pos : ∀ v, 0 < n v) (hc : Query c) :
    Generates (fun v => serialize (rectangles d (n v) (c v))) := by
  have left : Generates (fun v => (Rectangle.mk none (some (-(n v : Int))) d.top d.bottom
      (tile (c v) d.p d.height (fun i => (i:Int)-n v-d.p) d.row)).bits) :=
    rectangle _ _ _ _ hc ((Access.index.int.sub hn.int).sub (Signed.const d.p))
      (Access.const d.p) (Generates.fixed _) (Generates.fixed _) (left_tag hn pos)
  have right : Generates (fun v => (Rectangle.mk (some (n v : Int)) none d.top d.bottom
      (tile (c v) d.p d.height (fun i => (i:Int)+n v) d.row)).bits) :=
    rectangle _ _ _ _ hc (Access.index.int.add hn.int)
      (Access.const d.p) (Generates.fixed _) (right_tag hn) (Generates.fixed _)
  have body := left.append (right.append
    ((central d.top d.bottom d.height d.row n hn pos hc).append (Generates.fixed [])))
  cases hb : d.bounded with
  | false =>
    simp only [rectangles,caps,hb,Bool.false_eq_true,if_false,List.nil_append]
    exact (Generates.fixed (gamma 3)).append body
  | true =>
    have top : Generates (fun v => (Rectangle.mk none none none d.top
        (tile (c v) d.p d.t (fun i => i) (fun j => (j:Int)-d.h-d.t))).bits) :=
      rectangle _ _ _ _ hc Access.index.int (Access.const d.p)
        (Generates.fixed _) (Generates.fixed _) (Generates.fixed _)
    have bottom : Generates (fun v => (Rectangle.mk none none d.bottom none
        (tile (c v) d.p d.t (fun i => i) (fun j => (j:Int)+d.h))).bits) :=
      rectangle _ _ _ _ hc Access.index.int (Access.const d.p)
        (Generates.fixed _) (Generates.fixed _) (Generates.fixed _)
    simp only [rectangles,caps,hb,if_true]
    exact (Generates.fixed (gamma 5)).append (top.append (bottom.append body))

#print axioms middle
#print axioms generates

end CA.Weak.Rectangles.Window
