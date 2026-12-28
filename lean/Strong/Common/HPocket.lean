import HBank
import HClear

namespace CA.HRoute
open Op
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def Within (x0 x1 y0 y1 : Int) (z : Piece) : Prop :=
  x0 ≤ z.x ∧ z.x ≤ x1 ∧ x0 ≤ z.x' ∧ z.x' ≤ x1 ∧
  y0 ≤ z.y ∧ z.y ≤ y1 ∧ y0 ≤ z.y' ∧ z.y' ≤ y1
instance (x0 x1 y0 y1 : Int) (z : Piece) : Decidable (Within x0 x1 y0 y1 z) := by
  unfold Within
  infer_instance

def ordinary (r i : Int) : List Piece :=
  trace ⟨512*i+128,0,0,.E,.N⟩ (pair r 220 r)

theorem ordinary_bound (r i : Int) (h : 128 ≤ r) :
    ∀ z ∈ ordinary r i, Within (512*i+128) (512*i+384) (-(24+r)) 0 z := by
  simp [ordinary,pair,J,trace,piece,advance,go,Axis.dx,Axis.dy,Axis.rev,Within]
  omega

theorem ordinary_clear (r : Int) (h : 128 ≤ r) : Protected (pair r 220 r) :=
  pair_clear _ _ _ (by omega) (by decide) (by omega)

theorem ordinary_gap (r s i j : Int) (hr : 128 ≤ r) (hs : 128 ≤ s) (hz : i < j)
    (a b : Piece) (ha : a ∈ ordinary r i) (hb : b ∈ ordinary s j) : Apart a b 256 := by
  have p := ordinary_bound r i hr a ha
  have q := ordinary_bound s j hs b hb
  left
  unfold Within at p q
  unfold before
  omega

theorem parity_bound (host : Nat) (hr : host=453 ∨ host=461) (D : Int) :
    ∀ z ∈ trace initial (delay host 512 0 (parity D)), Within (-4) 512 (-256) 16 z := by
  unfold parity
  split <;> rcases hr with rfl|rfl <;>
    simp [delay,odd453,odd461,pair,J,trace,piece,advance,go,Axis.dx,Axis.dy,Axis.rev,
      initial,Within]

theorem parity_gap (host : Nat) (hr : host=453 ∨ host=461) (D r i : Int)
    (h : 128 ≤ r) (hi : 1 ≤ i) (a b : Piece)
    (ha : a ∈ trace initial (delay host 512 0 (parity D))) (hb : b ∈ ordinary r i) :
    Apart a b 128 := by
  have p := parity_bound host hr D a ha
  have q := ordinary_bound r i h b hb
  left
  unfold Within at p q
  unfold before
  omega

def sequence : List Int → Path
  | [] => []
  | r :: rs => block r ++ sequence rs

theorem bank_parts {n : Nat} {d B : Int} {w : Path} (h : Bank B n w d) :
    ∃ rs : List Int, rs.length=n ∧ sequence rs=w ∧
      ∀ r ∈ rs, 128 ≤ r ∧ r ≤ B ∧ Protected (pair r 220 r) := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons n w d r lo hi rest ih =>
    obtain ⟨rs,h1,h2,h3⟩ := ih
    refine ⟨r :: rs,by simp [h1],by simp [sequence,h2],?_⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨lo,hi,ordinary_clear _ lo⟩
    exact h3 _ hz

theorem pocket {host R : Nat} {D : Int} (hr : host=453 ∨ host=461)
    (hR : 64 ≤ R) (low : 511 + 316*(R:Int) ≤ D)
    (high : D ≤ 512 + 60*(R:Int) + 4*((R:Int)*R)) :
    ∃ rs : List Int, rs.length=R ∧
      Protected (delay host 512 0 (parity D)) ∧
      (∀ r ∈ rs, 128 ≤ r ∧ r ≤ 2*(R:Int) ∧ Protected (pair r 220 r)) ∧
      Valid host false (delay host 512 0 (parity D) ++ sequence rs) ∧
      run initial (delay host 512 0 (parity D) ++ sequence rs) =
        ⟨512*((R:Int)+1),0,512*((R:Int)+1)+D,.E,.N⟩ := by
  obtain ⟨w,d,h,hv,he⟩ := packed host hr R D hR low high
  obtain ⟨rs,hs,rfl,hl⟩ := bank_parts h
  refine ⟨rs,hs,delay_clear ?_,hl,hv,he⟩
  unfold parity
  split <;> constructor <;> intros <;> omega

end CA.HRoute
