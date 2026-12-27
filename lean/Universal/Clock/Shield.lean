/- Discard spare outputs on the next tile. Erasing these bits commutes with evolution. -/
import Universal.Clock.Path

namespace CA.Clock
open FourStreets
set_option maxHeartbeats 2000000

def lane (x : Int) := (x % 64 == 0 || x % 64 == 4 || x % 64 == 8 ||
                        x % 64 == 13 || x % 64 == 20 || x % 64 == 25 || x % 64 == 60)

theorem lane_adj {x y : Int} (a : lane x) (h : y = x+1 ∨ y = x-1) : lane y = false := by
  simp [lane] at *; omega

theorem lane_leg {n t i e p} (a : On n e i t p) : lane (perp (vert i) p) := by
  rw [a.track]
  obtain ⟨k, hk⟩ := line_stamp n e i a.ix
  unfold pitch at hk
  rw [Int.mul_assoc] at hk
  have ht : tag e i = 0 ∨ tag e i = 4 ∨ tag e i = 8 ∨ tag e i = 13 ∨
      tag e i = 20 ∨ tag e i = 25 ∨ tag e i = -4 := by
    rcases cases12 i a.ix with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [tag] <;> grind
  simp [lane]; omega

inductive Gate where
  | cross | fork | test | join | bend
deriving DecidableEq

def part : Gate → Part
  | .cross => .cross
  | .fork | .bend => .fork
  | .test => .test
  | .join => .join

def even (x y : Int) := (x + y) % 2 == 0
def spareH (g : Gate) (a : Bool) := if a then g == .bend else g == .test
def spareV (g : Gate) (a : Bool) := spareH g (!a)
abbrev Plan := Int → Int → Gate
def Sparse (P : Plan) := ∀ x y, P x y ≠ .cross → lane x ∧ lane y
def prev (x y : Int) := if y % 2 = 0 then x-1 else x+1
def trashH (P : Plan) (x y : Int) := spareH (P (prev x y) y) (even (prev x y) y)
def trashV (P : Plan) (x y : Int) := spareV (P x (prev y x)) (even x (prev y x))
def hardware (P : Plan) (x y : Int) : Part :=
  if trashH P x y then (if even x y then .test else .fork)
  else if trashV P x y then (if even x y then .fork else .test)
  else part (P x y)

abbrev Bits := Bool × Bool
def clean (g : Gate) (a : Bool) (h v : Bool) : Bits :=
  (!spareH g a && h, !spareV g a && v)
def logic (g : Gate) (a h v : Bool) : Bits :=
  let r := tileOut out a (part g) h v
  clean g a r.h r.v

theorem truth : ∀ a b, logic .cross true a b = (a,b) ∧
    logic .fork true a b = (a,a) ∧ logic .test true a b = (a && b,false) ∧
    logic .join true a b = (a || b,false) ∧ logic .bend true a b = (false,a) ∧
    logic .bend false a b = (b,false) ∧ logic .join false a false = (false,a) ∧
    logic .join true false b = (b,false) := by decide

def advance (P : Plan) (c : Config Bits) : Config Bits := fun x y =>
  logic (P x y) (even x y) (c (prev x y) y).1 (c x (prev y x)).2

def erase (P : Plan) (c : Config (Tile Part)) : Config Bits := fun x y =>
  clean (P x y) (even x y) (c x y).h (c x y).v

def Valid (P : Plan) (c : Config (Tile Part)) :=
  ∀ x y, (c x y).kind = hardware P x y ∧
    ((c x y).h → lane y) ∧ ((c x y).v → lane x)

theorem isoH {P : Plan} (hp : Sparse P) {x y} (h : trashH P x y) :
    lane x = false ∧ lane y ∧ P x y = .cross := by
  have hn : P (prev x y) y ≠ .cross := by
    intro e; simp [trashH,e,spareH] at h
  obtain ⟨u,v⟩ := hp _ _ hn
  have k : lane x = false := lane_adj u (by unfold prev; split <;> omega)
  exact ⟨k,v,by by_cases z : P x y = .cross; exact z; have := (hp _ _ z).1; grind⟩

theorem isoV {P : Plan} (hp : Sparse P) {x y} (h : trashV P x y) :
    lane y = false ∧ lane x ∧ P x y = .cross := by
  have hn : P x (prev y x) ≠ .cross := by
    intro e; simp [trashV,e,spareV,spareH] at h
  obtain ⟨u,v⟩ := hp _ _ hn
  have k : lane y = false := lane_adj v (by unfold prev; split <;> omega)
  exact ⟨k,u,by by_cases z : P x y = .cross; exact z; have := (hp _ _ z).2; grind⟩

theorem step_point {P : Plan} (hp : Sparse P) (x y : Int) (h v : Bool)
    (hh : h → lane y) (hv : v → lane x) :
    let r := tileOut out (even x y) (hardware P x y) h v
    (r.h → lane y) ∧ (r.v → lane x) ∧
    clean (P x y) (even x y) r.h r.v =
      logic (P x y) (even x y) (!trashH P x y && h) (!trashV P x y && v) := by
  dsimp only
  cases a : trashH P x y
  · cases b : trashV P x y
    · simp only [hardware,a,b,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
      refine ⟨?_,?_,rfl⟩
      · by_cases k : P x y = .cross
        · rw [k]; cases even x y <;> exact hh
        exact fun _ => (hp x y k).2
      · by_cases k : P x y = .cross
        · rw [k]; cases even x y <;> exact hv
        exact fun _ => (hp x y k).1
    · obtain ⟨u,_,k⟩ := isoV hp b
      have z : h = false := by grind
      simp only [hardware,a,b,z,k]
      cases even x y <;> cases v <;> exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,rfl⟩
  · obtain ⟨u,_,k⟩ := isoH hp a
    have z : v = false := by grind
    simp only [hardware,a,z,k,Bool.and_false]
    cases even x y <;> cases h <;> exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,rfl⟩

theorem commute {P : Plan} (hp : Sparse P) {c} (hc : Valid P c) :
    Valid P (streetStep out c) ∧ erase P (streetStep out c) = advance P (erase P c) := by
  have st (x y : Int) : streetStep out c x y =
      tileOut out (even x y) (hardware P x y) (c (prev x y) y).h (c x (prev y x)).v := by
    unfold streetStep even prev; rw [(hc x y).1]; split <;> split <;> rfl
  have aux (x y : Int) := step_point hp x y _ _ (hc (prev x y) y).2.1 (hc x (prev y x)).2.2
  constructor
  · intro x y; rw [st]
    refine ⟨?_,(aux x y).1,(aux x y).2.1⟩
    cases even x y <;> rfl
  · funext x y; unfold erase; rw [st]; exact (aux x y).2.2

theorem propagation {P : Plan} (hp : Sparse P) {c} (hc : Valid P c) (t : Nat) :
    Valid P (iter (streetStep out) t c) ∧
    erase P (iter (streetStep out) t c) = iter (advance P) t (erase P c) := by
  induction t generalizing c with
  | zero => exact ⟨hc,rfl⟩
  | succ t ih =>
    obtain ⟨v,h⟩ := commute hp hc
    rw [iter,iter,← h]; exact ih v

#print axioms propagation
#print axioms lane_leg
#print axioms four_exact
end CA.Clock
