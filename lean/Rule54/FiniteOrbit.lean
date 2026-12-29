import Universal.Bend
import FiniteRepeat
import GridCarry

/-! Finite exceptions to a moving uniform background. The origin search
uses no confinement assumption. The orbit algorithm takes a certified
radius and records the background as well as the contents of the square. -/
namespace CA.FiniteOrbit
open GridCarry MemoryLower

abbrev Sites := List (Int × Int)
abbrev Pattern := List (Int × Int × Bool)

def start (b : Bool) (s : Sites) : Config Bool :=
  fun x y => if (x,y) ∈ s then !b else b

theorem start_false (s : Sites) : start false s = fun x y => decide ((x,y) ∈ s) := by
  funext x y; simp [start]

theorem start_true (s : Sites) : start true s = neg (start false s) := by
  funext x y; simp [start,neg]

/-- Each recursive call shortens the remaining time by one and moves
at most one edge. The leaves of the recursion read the input list. -/
def cell (r : Rule) (c : Config Bool) : Nat → Config Bool
  | 0 => c
  | t+1 => fun x y =>
    let a := cell r c t
    r.next (a x y) (a x (y-1)) (a (x+1) y) (a x (y+1)) (a (x-1) y)

theorem cell_eq (r : Rule) (c : Config Bool) (t : Nat) :
    cell r c t = iter r.ca.step t c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    rw [cell,ih,iter_add _ t 1]
    exact (Rule.step_eq ..).symm

theorem cone (r : Rule) (t : Nat) (c d : Config Bool) (x y : Int)
    (h : ∀ i j : Int, (i-x).natAbs + (j-y).natAbs ≤ t → c i j = d i j) :
    cell r c t x y = cell r d t x y := by
  induction t generalizing x y with
  | zero => exact h _ _ (by omega)
  | succ t ih =>
    simp only [cell]
    congr 1 <;> apply ih <;> intro i j near <;> apply h <;> omega

/-- Budget N tests exactly the first N observations, starting at tick zero.
Use stride 1 or 2 and the opposite of the initial background as target. -/
def scan (r : Rule) (b : Bool) (s : Sites) (stride N : Nat) :=
  (List.range N).any fun t => cell r (start b s) (stride*t) 0 0 == !b

theorem scan_iff (r : Rule) (b : Bool) (s : Sites) (stride N : Nat) :
    scan r b s stride N = true ↔
      ∃ t < N, iter r.ca.step (stride*t) (start b s) 0 0 = !b := by
  simp [scan,List.any_eq_true,cell_eq]

theorem semidecide (r : Rule) (b : Bool) (s : Sites) (stride : Nat) :
    (∃ N, scan r b s stride N = true) ↔
      ∃ t, iter r.ca.step (stride*t) (start b s) 0 0 = !b := by
  simp only [scan_iff]
  constructor
  · rintro ⟨_,t,_,h⟩; exact ⟨t,h⟩
  · rintro ⟨t,h⟩; exact ⟨t+1,t,by omega,h⟩

def square (R : Nat) : Sites :=
  (interval R).flatMap fun x => (interval R).map fun y => (x,y)

theorem square_mem {R : Nat} {x y : Int} (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) :
    (x,y) ∈ square R :=
  List.mem_flatMap.mpr ⟨x,interval_mem hx,List.mem_map.mpr ⟨y,interval_mem hy,rfl⟩⟩

def radiusOf : Sites → Nat
  | [] => 0
  | (x,y)::ps => max (max x.natAbs y.natAbs) (radiusOf ps)

theorem radius_spec {x y : Int} {ps : Sites} (h : (x,y) ∈ ps) :
    x.natAbs ≤ radiusOf ps ∧ y.natAbs ≤ radiusOf ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp only [radiusOf]; omega
    · have := ih m; simp only [radiusOf]; omega

def Enclosed (R : Nat) (b : Bool) (c : Config Bool) :=
  ∀ x y, R < x.natAbs ∨ R < y.natAbs → c x y = b

theorem initial (s : Sites) (b : Bool) : Enclosed (radiusOf s) b (start b s) := by
  intro x y far
  exact if_neg (fun m => by have := radius_spec m; omega)

structure Frame where
  bg : Bool
  bits : List Bool
  deriving DecidableEq

def frame (R : Nat) (b : Bool) (c : Config Bool) : Frame :=
  ⟨b,(square R).map fun p => c p.1 p.2⟩

private def lookup (p : Int × Int) (b : Bool) : Sites → List Bool → Bool
  | q::qs, v::vs => if p = q then v else lookup p b qs vs
  | _, _ => b

private theorem lookup_map (p : Int × Int) (b : Bool) (s : Sites) (f : Int × Int → Bool) :
    lookup p b s (s.map f) = if p ∈ s then f p else b := by
  induction s with
  | nil => simp [lookup]
  | cons q qs ih =>
    by_cases h : p = q
    · simp [lookup,h]
    · simp [lookup,h,ih]

def Frame.read (R : Nat) (a : Frame) : Config Bool := fun x y =>
  lookup (x,y) a.bg (square R) a.bits

theorem read_frame {R : Nat} {b : Bool} {c : Config Bool} (h : Enclosed R b c) :
    Frame.read R (frame R b c) = c := by
  funext x y
  simp only [Frame.read,frame,lookup_map]
  split
  · rfl
  next m =>
    apply Eq.symm
    apply h
    apply Decidable.byContradiction
    intro e
    exact m (square_mem (by omega) (by omega))

/-- A finite implementation. Each step reads the previous frame only. -/
def evolve (r : Rule) (R : Nat) (b : Bool) (s : Sites) : Nat → Frame
  | 0 => frame R b (start b s)
  | t+1 =>
    let a := evolve r R b s t
    frame R (r.next a.bg a.bg a.bg a.bg a.bg) (r.ca.step (Frame.read R a))

def background (r : Rule) (b : Bool) := r.next b b b b b

def Confined (r : Rule) (R : Nat) (b : Bool) (s : Sites) :=
  ∀ t, Enclosed R (iter (background r) t b) (iter r.ca.step t (start b s))

variable {r : Rule} {R : Nat} {b : Bool} {s : Sites}

theorem evolve_eq (h : Confined r R b s) (t : Nat) :
    evolve r R b s t =
      frame R (iter (background r) t b) (iter r.ca.step t (start b s)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve,ih,iter_add _ t 1,iter_add _ t 1]
    simp only [read_frame (h t)]
    rfl

theorem read_eq (h : Confined r R b s) (t : Nat) :
    Frame.read R (evolve r R b s t) = iter r.ca.step t (start b s) := by
  rw [evolve_eq h,read_frame (h t)]

/-- Compare frame j to its predecessors. The exponential bound is a
termination budget. The list of candidate indices grows only up to j. -/
private def seek (f : Nat → Frame) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | fuel+1, j =>
    match (List.range j).find? (fun i => decide (f i = f j)) with
    | some i => (i,j)
    | none => seek f fuel (j+1)

private theorem seek_spec (f : Nat → Frame) (fuel j : Nat)
    (hit : ∃ a b, a < b ∧ j ≤ b ∧ b < j+fuel ∧ f a = f b) :
    let ij := seek f fuel j
    ij.1 < ij.2 ∧ f ij.1 = f ij.2 := by
  induction fuel generalizing j with
  | zero => obtain ⟨_,_,_,_,_,_⟩ := hit; omega
  | succ fuel ih =>
    rw [seek]
    split
    next i e =>
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),
        of_decide_eq_true (List.find?_some (p := fun u => decide (f u = f j)) e)⟩
    next e =>
      obtain ⟨a,b,lt,le,bd,eq⟩ := hit
      have ne : j ≠ b := by
        rintro rfl
        exact List.find?_eq_none.mp e a (List.mem_range.mpr lt) (decide_eq_true eq)
      exact ih (j+1) ⟨a,b,lt,by omega,by omega,eq⟩

def cycle (r : Rule) (R : Nat) (b : Bool) (s : Sites) :=
  seek (evolve r R b s) (2^((square R).length+1)+1) 0

/-- The same frame (including the exterior bit) gives the same entire plane. -/
theorem cycle_spec (h : Confined r R b s) :
    let ij := cycle r R b s
    ij.1 < ij.2 ∧ iter r.ca.step ij.1 (start b s) = iter r.ca.step ij.2 (start b s) := by
  let f := evolve r R b s
  let bits := fun i => (f i).bg :: (f i).bits
  have len (i : Nat) : (bits i).length = (square R).length+1 := by
    simp [bits,f,evolve_eq h,frame]
  have small (i : Nat) : number (bits i) < 2^((square R).length+1) := by
    rw [←len i]; exact number_lt _
  obtain ⟨i,j,lt,le,eq⟩ := collision (fun i => number (bits i)) (fun i _ => small i)
  have same : f i = f j := by
    have e := number_inj ((len i).trans (len j).symm) eq
    simp only [bits,List.cons.injEq] at e
    exact (show Frame.mk (f i).bg (f i).bits = Frame.mk (f j).bg (f j).bits from congr (congrArg Frame.mk e.1) e.2)
  have found := seek_spec f (2^((square R).length+1)+1) 0
    ⟨i,j,lt,by omega,by omega,same⟩
  refine ⟨found.1,?_⟩
  rw [←read_eq h,←read_eq h]
  exact congrArg (Frame.read R) found.2

def period (i j t : Nat) := if t < i then 0 else j-i

theorem recurrence {α : Type} {step : α → α} {a : α} {i j : Nat}
    (eq : iter step i a = iter step j a) (lt : i < j) (t k : Nat) :
    iter step (t+k*period i j t) a = iter step t a := by
  by_cases before : t < i
  · simp [period,before]
  have add (u : Nat) (hu : i ≤ u) : iter step (u+(j-i)) a = iter step u a := by
    calc
      _ = iter step (u-i) (iter step j a) := by rw [←iter_add,show u+(j-i) = j+(u-i) by omega]
      _ = iter step u a := by rw [←eq,←iter_add,show i+(u-i) = u by omega]
  simp only [period,if_neg before]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,add _ (by omega),ih]

theorem representative {i j : Nat} (lt : i < j) (u : Nat) :
    ∃ t < j, ∃ k, u = t+k*period i j t := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases early : u < j
    · exact ⟨u,early,0,by simp⟩
    obtain ⟨t,tr,k,e⟩ := ih (u-(j-i)) (by omega)
    have ge : ¬t < i := by
      intro before
      simp [period,before] at e
      omega
    refine ⟨t,tr,k+1,?_⟩
    rw [Nat.succ_mul,←Nat.add_assoc,←e,period,if_neg ge]
    omega

end CA.FiniteOrbit
