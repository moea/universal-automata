/-
The 4,096 rules of the paper (Section 2.2 to 2.4), and the exchange of live and dead.
-/
import Universal.Basic
namespace CA

/-- The class of a neighbourhood: 0, 1, 2a, 2o, 3, 4 live neighbours, numbered 0 to 5. Arguments: up, right, down, left. -/
def cls : Bool → Bool → Bool → Bool → Fin 6
  | false, false, false, false => 0
  | true, false, false, false | false, true, false, false | false, false, true, false | false, false, false, true => 1
  | true, true, false, false | false, true, true, false | false, false, true, true | true, false, false, true => 2
  | true, false, true, false | false, true, false, true => 3
  | false, true, true, true | true, false, true, true | true, true, false, true | true, true, true, false => 4
  | true, true, true, true => 5

/-- An isotropic rule: is a dead cell born, does a live cell survive, in each class. -/
structure Rule where
  born : Fin 6 → Bool
  surv : Fin 6 → Bool

def Rule.next (r : Rule) (x u ri d l : Bool) : Bool := if x then r.surv (cls u ri d l) else r.born (cls u ri d l)

/-- The rule with a given number: bit k is birth, bit 6 + k survival. -/
def Rule.ofNat (n : Nat) : Rule := ⟨fun k => n.testBit k, fun k => n.testBit (6 + k)⟩

def Rule.number (r : Rule) : Nat :=
  (List.finRange 6).foldl (fun s k => s + (if r.born k then 2 ^ k.val else 0) + (if r.surv k then 2 ^ (6 + k.val) else 0)) 0

def vonNeumann : List (Int × Int) := [(0, 0), (0, -1), (1, 0), (0, 1), (-1, 0)]

def Rule.ca (r : Rule) : Automaton Bool := ⟨vonNeumann, fun v => r.next (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩) (v ⟨3, by decide⟩) (v ⟨4, by decide⟩)⟩

/-- 0 with 4 and 1 with 3 live neighbours change places; 2a and 2o stay. -/
def flipCls : Fin 6 → Fin 6
  | 0 => 5 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 0

def Rule.exch (r : Rule) : Rule := ⟨fun k => !r.surv (flipCls k), fun k => !r.born (flipCls k)⟩

theorem Rule.next_exch (r : Rule) (x u ri d l : Bool) : r.exch.next (!x) (!u) (!ri) (!d) (!l) = !r.next x u ri d l := by
  cases x <;> cases u <;> cases ri <;> cases d <;> cases l <;> rfl

theorem Rule.exch_exch (r : Rule) : r.exch.exch = r := by
  have h : ∀ k, flipCls (flipCls k) = k := by decide
  cases r; simp [Rule.exch, h]

def neg (c : Config Bool) : Config Bool := fun x y => !c x y

theorem Rule.step_exch (r : Rule) (c : Config Bool) : r.exch.ca.step (neg c) = neg (r.ca.step c) := by
  funext x y; exact r.next_exch _ _ _ _ _

theorem Rule.iter_exch (r : Rule) (n : Nat) (c : Config Bool) : iter r.exch.ca.step n (neg c) = neg (iter r.ca.step n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [iter, r.step_exch, ih]

/-- Complementing the encoding preserves the side and time of every simulation. -/
theorem Runs.exch {S : Type} {r : Rule} {B : Config S → Config S} {w : Int} {g : Nat}
    (h : Runs r.ca.step B w g) : Runs r.exch.ca.step B w g := by
  obtain ⟨φ, hw, hg, inj, sim⟩ := h
  refine ⟨fun t i j => !φ t i j, hw, hg, ?_, ?_⟩
  · intro s t h; apply inj; intro i j a b c d
    simpa using h i j a b c d
  · intro c
    change iter _ _ (neg (enc w φ c)) = neg (enc w φ (B c))
    rw [r.iter_exch, sim]

/-- A rule and its exchange simulate the same automata (Section 2.4). -/
theorem Simulates.exch {T : Type} {r : Rule} {B : Automaton T} (h : Simulates r.ca B) :
    Simulates r.exch.ca B := by
  obtain ⟨w, g, run⟩ := h
  exact ⟨w, g, run.exch⟩

theorem IntrinsicallyUniversal.exch {r : Rule} (h : IntrinsicallyUniversal r.ca) : IntrinsicallyUniversal r.exch.ca :=
  fun n B => (h n B).exch

/-- The exchange numbers for the ten wire constructions of Theorem 2. -/
theorem exchange_numbers : [3824, 3832, 3760, 3768, 3792, 3800, 3736, 3728, 3312, 3320].map (fun n => (Rule.ofNat n).exch.number)
    = [3844, 3332, 3876, 3364, 3908, 3396, 3428, 3940, 3852, 3340] := by decide

/-- A check that the numbering says what it should: Banks' rule as a list of outcomes. -/
theorem banks_table : (List.finRange 6).map (Rule.ofNat 3824).born = [false, false, false, false, true, true] ∧
    (List.finRange 6).map (Rule.ofNat 3824).surv = [true, true, false, true, true, true] := by decide

#print axioms exchange_numbers
end CA
