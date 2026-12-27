/- A periodic circuit with a valid schedule gives an injective block simulation in U. -/
import Universal.Clock.Round
namespace CA.Clock
open FourStreets
set_option maxHeartbeats 1800000
variable {n x y u v : Int} {N : Net n} {g : Plan}

def Periodic {K : Type} (n : Int) (f : Config K) :=
  ∀ {x y u v}, Same n (x,y) (u,v) → f x y = f u v

theorem prev_eq (e : EqL n x u) (f : EqL n y v) : EqL n (prev x y) (prev u v) := by
  have h := f.mod64
  have k : prev x y - prev u v = x-u := by unfold prev; (repeat' first | split) <;> omega
  unfold EqL; rw [k]; exact e

theorem even_eq (e : EqL n x u) (f : EqL n y v) : even x y = even u v := by
  have := e.mod64; have := f.mod64
  unfold even; rw [show (x+y)%2=(u+v)%2 by omega]

theorem program_periodic (N : Net n) (p : Periodic n g) : Periodic n (program N g) := by
  intro x y u v a
  have l {q} : Same n q (x,y) ↔ Same n q (u,v) :=
    ⟨fun h => h.trans a,fun h => h.trans a.symm⟩
  have k : Node n (x,y) ↔ Node n (u,v) := by simp only [Node,l]
  have j (b : Bool) : Turn N (x,y) b ↔ Turn N (u,v) b := by simp only [Turn,l]
  simp only [program,even_eq a.1 a.2,p a]
  have j1 := j true; have j2 := j false
  split <;> (repeat' first | split) <;> grind

theorem hw_periodic (p : Periodic n g) : Periodic n (hardware g) := by
  intro x y u v e
  have a : EqL n (prev x y) (prev u v) := prev_eq e.1 e.2
  have b : EqL n (prev y x) (prev v u) := prev_eq e.2 e.1
  simp only [hardware,trashH,trashV,p e,even_eq e.1 e.2,@p (prev x y) y (prev u v) v ⟨a,e.2⟩,@p x (prev y x) u (prev v u) ⟨e.1,b⟩,
    even_eq a e.2,even_eq e.1 b]; rfl

def pack (P : Plan) (w : Config Bits) : Config (Tile Part) := fun x y =>
  ⟨hardware P x y,(w x y).1,(w x y).2⟩

def Registered (n : Int) (g : Plan) (w : Config Bits) : Prop :=
  ∀ x y, w x y ≠ (false,false) → Node n (x,y) ∧ g x y = .join

theorem init_ok (N : Net n) {w : Config Bits} (r : Registered n g w) :
    Valid (program N g) (pack (program N g) w) ∧
    erase (program N g) (pack (program N g) w) = w := by
  constructor
  · intro x y
    refine ⟨rfl,?_,?_⟩
    · intro h; exact (r x y (by intro k; simp [pack,k] at h)).1.lanes.2
    · intro h; exact (r x y (by intro k; simp [pack,k] at h)).1.lanes.1
  · funext x y
    simp only [pack,erase]
    by_cases k : w x y = (false,false)
    · rw [k]; simp [clean]
    obtain ⟨i,j⟩ := r x y k
    simp only [program,ite_eq_left i,j]; cases even x y <;> rfl

structure Compiled {S : Type} (B : Automaton S) (n : Int) (h : Nat) where
  net : Net n
  gates : Plan
  code : S → Config Bits
  pos : 0 < n
  periodic : Periodic n gates
  inj : BlockInjective (side n) code
  start : ∀ c, Registered n gates (enc (side n) code c)
  schedule : ∀ c, Cycle net gates h (enc (side n) code c) (enc (side n) code (B.step c))

variable {S : Type} {B : Automaton S} {h : Nat}

theorem Compiled.tiles (C : Compiled B n h) :
    Runs (streetStep out) B.step (side n) ((delay n).toNat * (h+1)) := by
  let P := program C.net C.gates
  let φ : S → Config (Tile Part) := fun s => pack P (C.code s)
  have per : Periodic n (hardware P) := hw_periodic (program_periodic C.net C.periodic)
  have key (c : Config S) :
      enc (side n) φ c = pack P (enc (side n) C.code c) := by
    have r (x : Int) : EqL n (x % side n) x := by
      unfold EqL; rw [Int.emod_def]; exact ⟨-(x/side n),by rw [Int.mul_neg]; omega⟩
    funext x y
    simp only [enc,φ,pack,show ∀ x y, hardware P (x % side n) (y % side n) =
      hardware P x y from fun x y => per ⟨r x,r y⟩]
  have pos := C.pos
  refine ⟨φ,by unfold side; omega,Nat.mul_pos (by unfold delay side; omega) (by omega),?_,?_⟩
  · intro s t e
    apply C.inj; intro x y hx ux hy uy
    have k := e x y hx ux hy uy
    exact Prod.ext (congrArg Tile.h k) (congrArg Tile.v k)
  intro c
  rw [key,key]
  obtain ⟨hc,hh⟩ := init_ok C.net (C.start c)
  have run := C.schedule c
  rw [← hh] at run
  have l := cycle_run pos hc run
  have v := (propagation (sparse C.net C.gates) hc ((delay n).toNat * (h+1))).1
  funext x y
  have e := congrFun (congrFun l x) y
  have helper (t : Tile Part) (d : Bits) (h : t.kind = hardware P x y)
      (k : (t.h,t.v) = d) : t = ⟨hardware P x y,d.1,d.2⟩ := by
    subst d; rw [← h]
  exact helper _ _ (v x y).1 e

theorem Compiled.bound (C : Compiled B n h) :
    Runs (Street Planar.out).step B.step (41600*n) (537600*n.toNat*(h+1)) := by
  have a := C.tiles
  rw [show side n = 2*(3200*n) by unfold side; omega] at a
  have b := four_exact.trans (quad_runs (m := 3200*n) a)
  rw [show (13 : Int)*(3200*n) = 41600*n by omega,← Nat.mul_assoc,
      show 21*(delay n).toNat = 537600*n.toNat by unfold delay side; omega] at b
  exact b

#print axioms Compiled.bound
end CA.Clock
