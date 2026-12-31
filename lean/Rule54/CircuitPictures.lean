import CircuitStripe

/-! # The entire read block depends on one source bit

The seam certificates determine a tile from a finite neighbourhood.
At the read tick we can check a stronger property on those same traces.
For each value of the central bit, the entire physical block agrees across
all choices of its neighbours. We discard only the extra simulation frame.
The waiting layers above it also agree at the corresponding clocks. -/
namespace CA.Weak.CircuitOccurrence

/-- Match one source cell with the corresponding cell of a reference
row. The whole column of tiles from the read layer upwards then matches
at the two read times. There is no condition on either neighbouring cell. -/
def UniformPictures (c : Chart) (r : Rule) (E : Rule54.Row → Config Bool) : Prop :=
  ∀ (a v : Rule54.Row) (k : Nat) (Z i : Int), Rule54.steps k a (Z+i) = v i →
    ∀ j : Int, j ≤ 0 → ∀ x y : Nat, x < c.W → y < c.H →
      tiles c (iter r.ca.step (c.G*k+c.d) (E a)) (j-k) (c.s*k-Z-i) x y =
      tiles c (iter r.ca.step c.d (E v)) j (-i) x y

private theorem cell_eq {b : CA.Shape} (ok : b.ok = true) {u v : Nat}
    (h : u &&& b.inner = v &&& b.inner) (x y : Nat) (hx : x < b.W) (hy : y < b.H) :
    b.cell u x y = b.cell v x y := by
  have cast (n : Nat) : ((n:Int)+1).toNat = n+1 := by omega
  have e := congrArg (fun s => b.cell s x y) h
  simpa only [Shape.cell,cellAt,cast,Nat.testBit_and,b.ok_inner ok x y hx hy,
    Bool.and_true] using e

namespace Wire
variable {r : Rule} {T : Tower} {g : List (Nat × Nat × Bool)}

/-- Binary incoming symbols are essential. For an arbitrary tower,
different nonzero symbols could encode the same source bit. -/
theorem binary (ok : T.Valid r local54) (later : T.later = [0,1])
    (a : Rule54.Row) (k : Nat) (i : Int) :
    T.gen (fun j => (a (-j)).toNat) k i = (Rule54.steps k a (T.s*k-i)).toNat := by
  have mem : T.gen (fun j => (a (-j)).toNat) k i ∈ [0,1] := by
    cases k with
    | zero => simp only [Tower.gen]; cases a (-i) <;> decide
    | succ k =>
      rw [← later]
      exact (ok.block_sound _ (ok.checked_rows.2 _ (symbols ok a) k i)).2.2.1
  have e := (ok.bits a k i).trans (congrFun (Detector.same k a) _)
  rw [← e]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h <;> rw [h] <;> rfl

theorem layer (ok : T.Valid r local54) (a : Rule54.Row) (t : Nat) (j i : Int)
    (hj : j ≤ 0) (x y : Nat) (hx : x < T.b.W) (hy : y < T.b.H) :
    tiles (chart T g) (iter r.ca.step t (T.plane a)) j i x y =
      block T r (t-T.G*(-j).toNat)
        ((T.gen (fun p => (a (-p)).toNat) (-j).toNat).shift i) x y := by
  dsimp only [tiles,chart]
  rw [ok.assembly,atTile _ hx hy,Tower.ev,if_pos hj]
  rfl

/-- Clock zero has a framed state. Only the exterior of the tile
depends on the frame, even for pixels on its inner boundary. -/
theorem waiting (ok : T.Valid r local54) (w : Row) (x y : Nat)
    (hx : x < T.b.W) (hy : y < T.b.H) :
    block T r 0 w x y = T.b.cell T.rest x y := by
  have cast (n : Nat) : ((n:Int)+1).toNat = n+1 := by omega
  simp only [block,Shape.cell,Shape.state,Tower.start,cellAt,cast,Nat.testBit_or,
    Nat.testBit_and,T.b.ok_inner ok.shape x y hx hy,
    T.b.frame_inner ok.shape (T.seams w) 0 x y hx hy,Bool.and_true,Bool.or_false]

private def picture (T : Tower) (r : Rule) (w : Row) : Nat :=
  T.b.state r (T.seams w) (T.start w) T.d &&& T.b.inner

/-- Compare every binary neighbourhood at the read tick with the constant
neighbourhood having the same bit at position zero. -/
def single (T : Tower) (r : Rule) : Bool :=
  (rowsOver [0,1] T.K).all fun w => picture T r w == picture T r (fun _ => w 0)

private theorem reference (ok : T.Valid r local54) (check : single T r = true)
    (w : Row) (hw : ∀ i, w i ∈ [0,1]) (x y : Nat) (hx : x < T.b.W) (hy : y < T.b.H) :
    block T r T.d w x y = block T r T.d (fun _ => w 0) x y := by
  obtain ⟨p,hp,agree⟩ := rows_over_all [0,1] w hw T.K
  obtain ⟨atZero,same,_⟩ := localPictures ok agree
  have e : picture T r p = picture T r (fun _ => p 0) :=
    eq_of_beq (List.all_eq_true.mp check p hp)
  rw [same T.d,← atZero]
  exact cell_eq ok.shape e x y hx hy

/-- The finite test suffices for two arbitrary binary rows. -/
theorem single_block (ok : T.Valid r local54) (check : single T r = true)
    (w p : Row) (hw : ∀ i, w i ∈ [0,1]) (hp : ∀ i, p i ∈ [0,1]) (e : w 0 = p 0)
    (x y : Nat) (hx : x < T.b.W) (hy : y < T.b.H) :
    block T r T.d w x y = block T r T.d p x y := by
  rw [reference ok check w hw x y hx hy,reference ok check p hp x y hx hy,e]

theorem uniformPictures (ok : T.Valid r local54) (later : T.later = [0,1])
    (early : T.d < T.G) (check : single T r = true) :
    UniformPictures (chart T g) r T.plane := by
  intro a v k Z i hi j hj x y hx hy
  rw [layer ok _ _ _ _ (by omega) _ _ hx hy, layer ok _ _ _ _ hj _ _ hx hy]
  dsimp only [chart]
  by_cases now : j = 0
  · subst j
    rw [show (-(0-(k:Int))).toNat = k by omega, show (-(0:Int)).toNat = 0 by omega,
        Nat.add_sub_cancel_left, Nat.mul_zero,Nat.sub_zero,Tower.gen]
    have bit (b : Bool) : b.toNat ∈ [0,1] := by cases b <;> decide
    refine single_block ok check _ _ ?_ ?_ ?_ x y hx hy
    · intro p
      rw [Row.shift,binary ok later]
      exact bit _
    · intro p
      exact bit _
    · simp only [Row.shift,Int.add_zero,binary ok later,Int.neg_neg,
        show T.s*k-(T.s*k-Z-i)=Z+i by omega,hi]
  · have big (u : Nat) : T.G*u+T.d ≤ T.G*(u+1) := by rw [Nat.mul_succ]; omega
    have aClock := Nat.le_trans (big k) (Nat.mul_le_mul_left T.G
      (show k+1 ≤ (-(j-k)).toNat by omega))
    have bClock := Nat.le_trans (big 0) (Nat.mul_le_mul_left T.G
      (show 0+1 ≤ (-j).toNat by omega))
    rw [Nat.sub_eq_zero_of_le aClock,
        Nat.sub_eq_zero_of_le (show T.d ≤ T.G*(-j).toNat by omega),
        waiting ok _ x y hx hy,waiting ok _ x y hx hy]

end Wire

namespace Stripe81
open CA.Stripe

theorem layer (a : Rule54.Row) (t : Nat) (j i : Int) (x y : Nat)
    (hx : x < 64) (hy : y < 128) :
    tiles (chart guards) (iter (Rule.ofNat 81).ca.step t (plane a)) j i x y =
      view .r54 (tile local54 a i j) (phase j t) x y := by
  have init : plane a = whole 64 128 (ev (valid .r54) a) 0 := begins _ _
  dsimp only [tiles,chart]
  rw [init,(tiling (valid .r54) a t).whole_eq _ (Nat.le_refl _)]
  exact atTile (ev (valid .r54) a) hx hy i j t

private def masked (l m r : Bool) : Nat := state .r54 (.block l m r) 4 &&& box.inner

private theorem checked (l m r : Bool) : masked l m r = masked false m false := by
  cases l <;> cases m <;> cases r <;> decide +kernel

/-- Rule 81 has a signed clock. The read tick is four. -/
theorem single_block (l m r l' r' : Bool) (x y : Nat) (hx : x < 64) (hy : y < 128) :
    view .r54 (.block l m r) 4 x y = view .r54 (.block l' m r') 4 x y :=
  cell_eq (Shape.box_ok 64 128 (by decide) (by decide))
    ((checked l m r).trans (checked l' m r').symm) x y hx hy

/-- All upper rows have the same negative clock on the two runs.
Their pictures can alternate, but are independent of the tile's inputs. -/
theorem uniformPictures : UniformPictures (chart guards) (Rule.ofNat 81) plane := by
  intro a v k Z i hi j hj x y hx hy
  rw [layer _ _ _ _ _ _ hx hy,layer _ _ _ _ _ _ hx hy]
  dsimp only [chart]
  rw [show phase (j-k) (516*k+4) = phase j 4 by
    rw [phase,phase,if_pos hj,if_pos (show j-(k:Int) ≤ 0 by omega)]; omega]
  by_cases now : j = 0
  · subst j
    have eq : iter (rowStep local54) k a = Rule54.steps k a := Detector.same k a
    rw [tile,tile,if_pos (show (0:Int)-k ≤ 0 by omega),if_pos (Int.le_refl _),
        show (-(0-(k:Int))).toNat = k by omega, eq]
    simp only [Int.zero_mul,Int.neg_zero,Int.toNat_zero,iter]
    rw [show -(0-Z-i) = Z+i by omega,Int.neg_neg,hi]
    exact single_block _ _ _ _ _ x y hx hy
  · have pre : phase j 4 < 0 := by rw [phase,if_pos hj]; omega
    simp only [view,CA.Stripe.word,tag,if_pos pre]

end Stripe81

end CA.Weak.CircuitOccurrence
