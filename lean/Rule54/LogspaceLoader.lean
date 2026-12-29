import Rule54Lean.SourceQueue

/-!
A compact loader for a different deletion-two program. This module checks
the symbol folding and the sweeps, independently of the physical stations.
The binary stream calculation is described in Logspace.md.
-/
namespace Detector.Loader
open Rule54Lean Weighted
abbrev Code := Fin 151

/-- The 17 source letters with duplicate productions used by the loader. -/
def fold (a : Code) : Code :=
  match a.val with
  | 18 => 8 | 19 | 46 => 9 | 20 | 47 => 10 | 39 => 29 | 40 => 30
  | 56 | 59 => 49 | 57 | 60 => 50 | 58 => 48 | 69 | 79 => 26
  | 70 | 80 => 27 | 78 => 68
  | _ => a

def prod (a : Code) : List Code :=
  match a.val with
  | 18 => [20,20] | 19 => [0,1] | 20 => [18,19]
  | 39 => [46,46] | 40 => [2,2] | 46 => [39,40]
  | 47 => [58,59] | 56 => [59,58,57] | 57 => []
  | 58 => [47,57] | 59 => [56,57]
  | 60 => [69,70] | 69 => [60,57] | 70 => [60,57,78,79]
  | 78 => [80,80] | 79 => [3,3] | 80 => [78,79,78,79]
  | _ => (SourceMachine.codedRules a).val.map fold

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem table : ∀ a : Code, (prod a).length < 5 ∧
    prod (fold a) = (SourceMachine.codedRules a).val.map fold ∧
    (fold a = 98 ↔ a = 98) := by decide +kernel

def rules : Weighted.Rules := fun a => ⟨prod a,(table a).1⟩

theorem step_fold (w : List Code) :
    Tag.step prod (w.map fold) =
      (Tag.step (fun a => (SourceMachine.codedRules a).val) w).map (List.map fold) := by
  match w with
  | [] | [_] => rfl
  | a::_::xs => simp [Tag.step,(table a).2.1]

/-- The next bit at each position is the inclusive prefix parity.
The last component is also the parity passed to the next segment. -/
def scanBits : Bool → List Bool → List Bool × Bool
  | p, [] => ([],p)
  | p, b::bs =>
    let z := scanBits (p ^^ b) bs
    ((p ^^ b) :: z.1,z.2)

def source (v : List Bool) : List Code :=
  v.flatMap fun b => [if b then 56 else 47,57]
def inter (v : List Bool) : List Code :=
  v.flatMap fun b => if b then [59,58,57] else [58,59]

def start (x y : List Bool) (l r : Nat) : List Code :=
  [18,19] ++ Tag.copies l [39,40] ++ [0,0] ++ source x ++
    [60,57] ++ Tag.copies r [78,79] ++ source y

def halfway (x y : List Bool) (l r : Nat) : List Code :=
  [20,20] ++ Tag.copies l [46,46] ++ [0,0] ++ inter x ++
    [69,70] ++ Tag.copies r [80,80] ++ inter y

private theorem source_emit (p : Bool) (v : List Bool) :
    Tag.phase p (source v) = p ∧
    Tag.emit prod p (source v) = if p then inter v else [] := by
  induction v with
  | nil => cases p <;> constructor <;> rfl
  | cons b bs ih =>
    cases b <;> cases p <;>
      simp [source,inter,List.flatMap_cons,Tag.phase,Tag.emit,prod] at ih ⊢ <;> simp_all

private theorem inter_emit (p : Bool) (v : List Bool) :
    Tag.phase (!p) (inter v) = !(scanBits p v).2 ∧
    Tag.emit prod (!p) (inter v) = source (scanBits p v).1 := by
  induction v generalizing p with
  | nil => constructor <;> rfl
  | cons b bs ih =>
    specialize ih (p ^^ b)
    cases b <;> cases p <;>
      simp [source,inter,List.flatMap_cons,Tag.phase,Tag.emit,prod,scanBits] at ih ⊢ <;> simp_all

private theorem twice (k : Nat) (a b : Code) :
    Tag.copies k [a,b,a,b] = Tag.copies (2*k) [a,b] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Tag.copies,ih]
    rfl

private theorem guard_rule : (SourceMachine.codedRules 0).val.map fold = [0,0] := rfl

/-- Each deletion in the prefix has an active letter different from 98. -/
inductive Quiet : List Code → List Code → Prop where
  | done (xs) : Quiet xs xs
  | pop {a b xs ys} : a ≠ 98 → Quiet (xs ++ prod a) ys → Quiet (a::b::xs) ys

theorem Quiet.trans {u v w} (h : Quiet u v) (g : Quiet v w) : Quiet u w := by
  induction h with
  | done => exact g
  | pop a _ ih => exact .pop a (ih g)

theorem Quiet.runs {u v} (h : Quiet u v) : Tag.Runs prod u v := by
  induction h with
  | done => exact .refl _
  | pop _ _ ih => exact .cons rfl ih

private theorem rest (xs acc : List Code) (ne : acc ≠ []) (ok : 98 ∉ xs) :
    Quiet (xs ++ acc) (Tag.trim (Tag.phase true xs) (acc ++ Tag.emit prod true xs)) := by
  match xs with
  | [] => simpa [Tag.trim, Tag.phase, Tag.emit] using Quiet.done acc
  | [a] =>
    cases acc with
    | nil => contradiction
    | cons b bs =>
      apply Quiet.pop (by intro e; simp [e] at ok)
      simp [Tag.trim, Tag.phase, Tag.emit, Quiet.done]
  | a::b::xs =>
    apply Quiet.pop (by intro e; simp [e] at ok)
    simpa [Tag.phase, Tag.emit, List.append_assoc] using
      rest xs (acc ++ prod a) (by simp [ne]) (by simp at ok; exact ok.2.2)
termination_by xs.length

private theorem sweep (a b : Code) (xs : List Code)
    (hp : prod a ≠ []) (ha : a ≠ 98) (ok : 98 ∉ xs) :
    Quiet (a::b::xs) (Tag.trim (Tag.phase true (a::b::xs)) (Tag.emit prod true (a::b::xs))) := by
  apply Quiet.pop ha
  simpa [Tag.phase, Tag.emit] using rest xs (prod a) hp ok

private theorem copies_safe {w : List Code} (n : Nat) (ok : 98 ∉ w) : 98 ∉ Tag.copies n w := by
  induction n with
  | zero => simp [Tag.copies]
  | succ n ih => simp [Tag.copies, ok, ih]

private theorem source_safe (w : List Bool) : 98 ∉ source w := by
  induction w with
  | nil => simp [source]
  | cons b w ih =>
    cases b <;> simp [source,List.flatMap_cons] at * <;> grind

private theorem inter_safe (w : List Bool) : 98 ∉ inter w := by
  induction w with
  | nil => simp [inter]
  | cons b w ih =>
    cases b <;> simp [inter,List.flatMap_cons] at * <;> grind

theorem quiet_initial_sweep (x y : List Bool) (l r : Nat) :
    Quiet (start x y l r) (halfway x y l r) := by
  let w : List Code := Tag.copies l [39,40] ++ [0,0] ++ source x ++
    [60,57] ++ Tag.copies r [78,79] ++ source y
  have h := sweep 18 19 w (by decide) (by decide) (by
    have hl := copies_safe (w:=[39,40]) l (by decide)
    have hr := copies_safe (w:=[78,79]) r (by decide)
    simp [w,hl,hr,source_safe] <;> decide)
  have target : Tag.trim (Tag.phase true (18::19::w)) (Tag.emit prod true (18::19::w)) = halfway x y l r := by
    simp [w,halfway,Tag.phase,Tag.emit,Tag.trim,Tag.emit_copies_pair,
      (source_emit true x).1,(source_emit true x).2,(source_emit true y).1,(source_emit true y).2,
      prod,guard_rule,List.append_assoc]
  exact target ▸ h

/-- One pair of sweeps doubles the accumulated right counter and
adds the first parity. The second parity decides whether to trim. -/
theorem quiet_double_sweep (x y : List Bool) (l r : Nat) :
    let u := scanBits false x
    let v := scanBits u.2 y
    Quiet (start x y l r) (Tag.trim (!v.2) (start u.1 v.1 l (2*r+u.2.toNat))) := by
  refine Quiet.trans (quiet_initial_sweep x y l r) ?_
  let w : List Code := Tag.copies l [46,46] ++ [0,0] ++ inter x ++
    [69,70] ++ Tag.copies r [80,80] ++ inter y
  have h := sweep 20 20 w (by decide) (by decide) (by
    have hl := copies_safe (w:=[46,46]) l (by decide)
    have hr := copies_safe (w:=[80,80]) r (by decide)
    simp [w,hl,hr,inter_safe] <;> decide)
  have f := inter_emit false x
  have g := inter_emit (scanBits false x).2 y
  have eq : Tag.trim (Tag.phase true (20::20::w)) (Tag.emit prod true (20::20::w)) =
      Tag.trim (!(scanBits (scanBits false x).2 y).2)
        (start (scanBits false x).1 (scanBits (scanBits false x).2 y).1 l
          (2*r+(scanBits false x).2.toNat)) := by
    generalize scanBits false x = u at *
    rcases u with ⟨u,p⟩
    cases p <;> simp at f g ⊢ <;>
      simp [w,start,Tag.phase,Tag.emit,Tag.emit_copies_pair,Tag.trim,
        f.1,f.2,g.1,g.2,prod,guard_rule,List.append_assoc,twice,Tag.copies]
  exact eq ▸ h

def released (l r : Nat) : List Code :=
  [1] ++ Tag.copies l [2,2] ++ [0,0] ++ Tag.copies r [3,3]

theorem quiet_release_sweep (x y : List Bool) (l r : Nat) :
    Quiet (start x y l r).tail (released l r) := by
  let w : List Code := Tag.copies l [39,40] ++ [0,0] ++ source x ++
    [60,57] ++ Tag.copies r [78,79] ++ source y
  have ne : w ≠ [] := by simp [w]
  obtain ⟨a,v,e⟩ := List.exists_cons_of_ne_nil ne
  have h := sweep 19 a v (by decide) (by decide) (by
    have hl := copies_safe (w:=[39,40]) l (by decide)
    have hr := copies_safe (w:=[78,79]) r (by decide)
    have hw : 98 ∉ w := by simp [w,hl,hr,source_safe] <;> decide
    rw [e] at hw
    exact fun hv => hw (List.mem_cons_of_mem _ hv))
  rw [←e] at h
  have eq : Tag.trim (Tag.phase true (19::w)) (Tag.emit prod true (19::w)) =
      released l r := by
    simp [w,released,Tag.phase,Tag.emit,Tag.trim,Tag.emit_copies_pair,
      (source_emit false x).1,(source_emit false x).2,(source_emit false y).1,(source_emit false y).2,
      prod,guard_rule,List.append_assoc]
  exact eq ▸ h

theorem initial_sweep (x y : List Bool) (l r : Nat) :
    Tag.Runs prod (start x y l r) (halfway x y l r) :=
  (quiet_initial_sweep x y l r).runs

theorem double_sweep (x y : List Bool) (l r : Nat) :
    let u := scanBits false x
    let v := scanBits u.2 y
    Tag.Runs prod (start x y l r) (Tag.trim (!v.2) (start u.1 v.1 l (2*r+u.2.toNat))) :=
  (quiet_double_sweep x y l r).runs

theorem release_sweep (x y : List Bool) (l r : Nat) :
    Tag.Runs prod (start x y l r).tail (released l r) :=
  (quiet_release_sweep x y l r).runs

private theorem fold_pairs (a : SourceMachine.Symbol) (k : Nat) :
    ((Tag.copies k [a,a]).map SourceMachine.symbolCode).map fold =
      Tag.copies k [fold (SourceMachine.symbolCode a),fold (SourceMachine.symbolCode a)] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Tag.copies,List.map_append,ih]; rfl

theorem initial_word (t : SourceMachine.Tape) (h : t.head = false) :
    (((SourceMachine.encode 0 t false).map SourceMachine.symbolCode).map fold) =
      released (SourceMachine.bits t.left) (SourceMachine.bits t.right) := by
  simp only [SourceMachine.encode,Tag.encoding,h,Tag.single,
    List.map_append,fold_pairs]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_nil,List.append_nil]
  rfl

#print axioms table
#print axioms double_sweep
#print axioms release_sweep
#print axioms initial_word
end Detector.Loader
