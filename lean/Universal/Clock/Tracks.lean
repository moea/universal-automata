/- Residues identify the rows and columns reserved for each run. -/
import Universal.Clock.Route
namespace CA.Clock
set_option maxHeartbeats 3000000
variable {n a b x y : Int} {e f : Cable} {i j : Nat}

def EqL (n a b : Int) : Prop := side n ∣ a - b
theorem EqL.symm (h : EqL n a b) : EqL n b a := by
  unfold EqL at *
  rw [show b - a = -(a-b) by omega]; exact Int.dvd_neg.mpr h
theorem EqL.small (_hn : n > 0) (h : EqL n a b)
    (l : -side n < a-b) (u : a-b < side n) : a=b := by
  have aux : ∀ d : Int, side n ∣ d → 0 < d → side n ≤ d :=
    fun _ => fun hd hp => Int.le_of_dvd hp hd
  have := aux (a-b) h
  have := aux (b-a) h.symm
  omega

def tag (e : Cable) : Nat → Int
  | 0 => 0
  | 1 => if e.send then 4 else 0
  | 2 => 8
  | 3 => 13
  | 4 => 13
  | 5 => 8
  | 6 => 20
  | 7 => 25
  | 8 => 25
  | 9 => 20
  | 10 => if e.recv then 0 else -4
  | _ => 0
def key (e : Cable) (i : Nat) :=
  if i < 2 then (if vert i then e.src else -e.src)
  else if i < 10 then e.num
  else if vert i then e.dst else -e.dst
def stamp (n z k r : Int) : Prop := pitch n ∣ z - (64*k+r)
def line (n : Int) (e : Cable) (i : Nat) := perp (vert i) (pt n e i)
theorem line_stamp (n : Int) (e : Cable) (i : Nat) (hi : i < 12) :
    stamp n (line n e i) (key e i) (tag e i) := by
  rcases cases12 i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [stamp,line,key,tag,pt,perp,vert,xs,ys,u,v,w,l,anchor,move,side,pitch] <;>
    (repeat' first | split) <;>
    first | (apply Int.dvd_refl) | (exact ⟨50, by omega⟩) | (exact ⟨-50, by omega⟩) |
      (exact ⟨150, by omega⟩) | (exact ⟨65, by omega⟩) | (exact ⟨95, by omega⟩) |
      (exact ⟨80, by omega⟩) | (exact ⟨-10, by omega⟩) | (exact ⟨70, by omega⟩) |
      (exact ⟨30, by omega⟩) | (exact ⟨10, by omega⟩) | (exact ⟨130, by omega⟩) |
      (exact ⟨-65, by omega⟩) | (exact ⟨105, by omega⟩) | (exact ⟨20, by omega⟩)

theorem stamp_match {r s : Int} (ha : stamp n a x r) (hb : stamp n b y s)
    (h : EqL n a b) (rr : -32 ≤ r ∧ r < 32) (ss : -32 ≤ s ∧ s < 32) :
    r = s ∧ n ∣ x - y := by
  have hh : pitch n ∣ a - b := Int.dvd_trans (show pitch n ∣ side n from ⟨100,by unfold pitch side; omega⟩) h
  have hd := Int.dvd_sub (Int.dvd_sub hh ha) hb
  have he := Int.dvd_add (Int.dvd_sub hh ha) hb
  obtain ⟨k,hk⟩ := he
  unfold pitch at hk
  rw [Int.mul_assoc] at hk
  exact ⟨by omega, k, by omega⟩

theorem close_ids (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (h : n ∣ x-y) : x=y := by
  have := Int.le_of_dvd (a:=n) (b:=x-y)
  have := Int.le_of_dvd (a:=n) (b:=y-x)
  have h' : n ∣ y-x := by rw [show y-x = -(x-y) by omega]; exact Int.dvd_neg.mpr h
  grind

theorem identifies (_he : Fits n e) (_hf : Fits n f)
    (hi : i < 12) (hj : j < 12) (hv : vert i = vert j)
    (h : EqL n (line n e i) (line n f j)) :
    tag e i = tag f j ∧ n ∣ key e i - key f j :=
  stamp_match (line_stamp n e i hi) (line_stamp n f j hj) h
    (by rcases cases12 i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag] <;> split <;> decide)
    (by rcases cases12 j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag] <;> split <;> decide)
end CA.Clock
