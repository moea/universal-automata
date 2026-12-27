import Periodic

/-! A necessary four-step test for unit-speed one-bit columns.
Keep triples of adjacent labels with a valid centre update. At the next
time keep a triple only if it is the output of three overlapping triples
at the preceding time. This relaxation forgets correlations across time. -/
namespace CA.Strip54.Cone

abbrev Label := Bool × Bool

def val (x : Label) (a : Bool) := if a then x.2 else x.1

def output (r : Rule) (u a d : Label) (l m b : Bool) :=
  r.next (val a m) (val u m) (val a b) (val d m) (val a l)

def correct (r : Rule) (u a d z : Label) : Prop :=
  ∀ l m b : Bool, output r u a d l m b = val z (local54 l m b)

instance (r : Rule) (u a d z : Label) : Decidable (correct r u a d z) := by
  unfold correct; infer_instance

structure Edge where
  up : Label
  mid : Label
  down : Label
  out : Label

def labels : List Label := [(false,false),(false,true),(true,false),(true,true)]

def moves (r : Rule) : List Edge := labels.flatMap fun u => labels.flatMap fun a =>
  labels.filterMap fun d =>
    let z := (output r u a d false false false, output r u a d false false true)
    if correct r u a d z then some ⟨u,a,d,z⟩ else none

def possible (q : List Edge) (e : Edge) : Bool :=
  q.any fun b => b.out == e.mid &&
    (q.any fun a => a.out == e.up && a.mid == b.up && a.down == b.mid) &&
    (q.any fun c => c.out == e.down && c.up == b.mid && c.mid == b.down)

def live (all : List Edge) : Nat → List Edge
  | 0 => all
  | t+1 => all.filter (possible (live all t))

def survives (n : Nat) :=
  (live (moves (Rule.ofNat n)) 3).any fun e => e.out.1 != e.out.2

private theorem listed (l : Label) : l ∈ labels :=
  (show ∀ x y : Bool, (x,y) ∈ labels by decide) l.1 l.2

private theorem move {u a d z : Label} {r : Rule} (ok : correct r u a d z) :
    (⟨u,a,d,z⟩ : Edge) ∈ moves r := by
  have hz : (output r u a d false false false, output r u a d false false true) = z :=
    Prod.ext (ok false false false) (ok false false true)
  refine List.mem_flatMap.mpr ⟨u,listed _,List.mem_flatMap.mpr ⟨a,listed _,?_⟩⟩
  exact List.mem_filterMap.mpr ⟨d,listed _,by simp only [hz,if_pos ok]⟩

def edge (f : Nat → Int → Label) (t : Nat) (y : Int) : Edge :=
  ⟨f t (y-1),f t y,f t (y+1),f (t+1) y⟩

/-- Whenever the eight source triples occur at each of the four input
times, exact simulation imposes the following local compatibility checks.
No periodicity in time or in the vertical coordinate is required. -/
theorem necessary (n : Nat) (f : Nat → Int → Label)
    (ok : ∀ t, t < 4 → ∀ y, correct (Rule.ofNat n)
      (f t (y-1)) (f t y) (f t (y+1)) (f (t+1) y))
    (y : Int) (diff : (f 4 y).1 ≠ (f 4 y).2) : survives n = true := by
  have mem (t : Nat) (ht : t < 4) (i : Int) :
      edge f t i ∈ live (moves (Rule.ofNat n)) t := by
    induction t generalizing i with
    | zero => exact move (ok _ ht _)
    | succ t ih =>
      refine List.mem_filter.mpr ⟨move (ok _ ht _),List.any_eq_true.mpr
        ⟨_,ih (by omega) i,?_⟩⟩
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_,?_⟩,?_⟩
      · simp [edge]
      · exact List.any_eq_true.mpr ⟨_,ih (by omega) (i-1),by simp [edge]⟩
      · exact List.any_eq_true.mpr ⟨_,ih (by omega) (i+1),by simp [edge]⟩
  exact List.any_eq_true.mpr ⟨_,mem 3 (by decide) y,by simpa [edge] using diff⟩

private def seed (t : Nat) (l m b : Bool) : Int → Bool :=
  let words := [[0,4,2,6,1,5,3,7], [0,6,3,8,1,17,2,4],
                [0,4,2,14,1,28,3,6], [0,6,3,8,1,16,2,4]]
  let w := (words.getD t []).getD (4*l.toNat+2*m.toNat+b.toNat) (0 : Nat)
  fun x => w.testBit (x+1+t).toNat

set_option maxHeartbeats 0 in
private theorem triples : ∀ t ∈ List.range 4, ∀ l m b : Bool,
    let v := iter step54 t (seed t l m b)
    v (-1) = l ∧ v 0 = m ∧ v 1 = b := by decide +kernel

def plane (f : Nat → Int → Label) (t : Nat) (u : Int → Bool) : Config Bool :=
  fun x y => val (f t y) (iter step54 t u x)

/-- A row distinguishing the source bits at time four forces survival,
even when the labels depend arbitrarily on time and vertical position. -/
theorem four_ticks (n : Nat) (f : Nat → Int → Label)
    (sim : ∀ t, t < 4 → ∀ u, (Rule.ofNat n).ca.step (plane f t u) = plane f (t+1) u)
    (y : Int) (diff : (f 4 y).1 ≠ (f 4 y).2) : survives n = true := by
  apply necessary n f _ y diff
  intro t ht i l m b
  obtain ⟨hl,hm,hb⟩ := triples t (List.mem_range.mpr ht) l m b
  have eq := congrFun (congrFun (sim t ht (seed t l m b)) 0) i
  have next (u : Int → Bool) : iter step54 (t+1) u = step54 (iter step54 t u) := by
    rw [iter_add]; rfl
  rw [Rule.step_eq] at eq
  simp only [plane,next,step54,Int.zero_sub,Int.zero_add,hl,hm,hb] at eq
  exact eq

/-- Independent evaluation of the finite search. This is a regression
check, outside the trusted proofs of the catalogue lower bounds. -/
def checkList : Bool :=
  let known := Detector.Periodic.cert.map fun a => representative a.1
  let found := ((List.range 4096).filter survives).map representative
  known.length == 82 && known.all found.contains && found.all known.contains

#guard checkList

end CA.Strip54.Cone
