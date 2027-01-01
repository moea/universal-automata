import Rule54Lean.SourceQueue
import TagLoader.Main

/-!
A loader for both counters of the interpreter. This module replaces
LogspaceLoader in the `loader2` replay. Twenty source letters with duplicate
productions are reused. The sweeps are the abstract ones of TagLoader,
carried to the 151 codes by a map of alphabets.
-/
namespace Detector.Loader
open Rule54Lean Weighted
abbrev Code := Fin 151

/-- The 20 source letters with duplicate productions used by the loader. -/
def fold (a : Code) : Code :=
  match a.val with
  | 18 => 8 | 19 | 46 | 86 => 9 | 20 | 47 | 87 => 10 | 39 => 29 | 40 => 30
  | 56 | 59 => 49 | 57 | 60 => 50 | 58 => 48 | 69 | 79 => 26
  | 70 | 80 => 27 | 78 => 68 | 125 => 5
  | _ => a

def prod (a : Code) : List Code :=
  match a.val with
  | 18 => [20,20] | 19 => [0,1] | 20 => [18,19]
  | 39 => [46,46] | 40 => [2,2] | 46 => [39,40,39,40]
  | 47 => [58,59] | 56 => [59,58,57] | 57 => []
  | 58 => [47,57] | 59 => [56,57]
  | 60 => [69,70] | 69 => [60,57] | 70 => [60,57,78,79]
  | 78 => [80,80] | 79 => [3,3] | 80 => [78,79,78,79]
  | 86 => [87,125] | 87 => [86,57] | 125 => [86,57,39,40]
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

theorem scanBits_eq (p : Bool) (v : List Bool) :
    scanBits p v = (TagLoader.pxor p v, TagLoader.carry p v) := by
  induction v generalizing p with
  | nil => rfl
  | cons b bs ih => simp [scanBits, TagLoader.pxor, TagLoader.carry, ih]

def source (v : List Bool) : List Code :=
  v.flatMap fun b => [if b then 56 else 47,57]

/-- First form of the word: left stream and switch, left counter, guards,
the middle stream (a copy of the left stream followed by the right stream),
right switch and counter, and the timing stream. -/
def start (x1 x2 y : List Bool) (l r : Nat) : List Code :=
  [18,19] ++ source x1 ++ [86,57] ++ Tag.copies l [39,40] ++ [0,0] ++ source x2 ++
    [60,57] ++ Tag.copies r [78,79] ++ source y

def released (l r : Nat) : List Code :=
  [1] ++ Tag.copies l [2,2] ++ [0,0] ++ Tag.copies r [3,3]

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

/-! ### The abstract loader on the 151 codes -/

open TagLoader (Sym)

/-- The codes of the abstract letters. -/
def code : Sym → Code
  | .Q => 18 | .J => 19 | .V => 20
  | .U => 39 | .L => 40 | .W => 46
  | .R => 78 | .Ee => 79 | .T => 80
  | .A => 47 | .C => 56 | .Z => 57 | .B => 58 | .D => 59
  | .Pl => 86 | .Il => 87 | .Fl => 125
  | .Pr => 60 | .Ir => 69 | .Fr => 70
  | .gd => 0 | .hd => 1 | .ca => 2 | .cb => 3

theorem code_prod (x : Sym) (h : TagLoader.Own x) :
    prod (code x) = (TagLoader.prod x).map code := by
  cases x <;> first | rfl | exact absurd h (by simp [TagLoader.Own, TagLoader.own])

theorem code_quiet (x : Sym) (h : TagLoader.Own x) : code x ≠ 98 := by
  cases x <;> decide

theorem quiet_of_run {n : Nat} {u v : List Code}
    (h : TagLoader.Run prod (fun y => ∃ x, TagLoader.Own x ∧ code x = y) n u v) : Quiet u v := by
  induction h with
  | refl => exact .done _
  | cons s _ ih =>
    obtain ⟨x,hx,rfl⟩ := s
    exact .pop (code_quiet x hx) ih

theorem quiet_of_abstract {n : Nat} {u v : List Sym}
    (h : TagLoader.Run TagLoader.prod TagLoader.Own n u v) :
    Quiet (u.map code) (v.map code) :=
  quiet_of_run (h.map code code_prod)

private theorem map_sigma (v : List Bool) : (TagLoader.sigma v).map code = source v := by
  induction v with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [TagLoader.sigma, source, List.flatMap_cons, code] at ih ⊢ <;> exact ih

private theorem map_pow (w : List Sym) (n : Nat) :
    (TagLoader.pow w n).map code = Tag.copies n (w.map code) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TagLoader.pow, Tag.copies, ih]

private theorem replicate_pair (x : Code) (n : Nat) :
    List.replicate (2*n) x = Tag.copies n [x,x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1) = 2*n+1+1 := by omega
    rw [e]
    simp only [List.replicate_succ, Tag.copies, List.cons_append, List.nil_append]
    rw [← ih]

theorem map_body (x1 x2 y : List Bool) (l r : Nat) :
    (TagLoader.body1 l r x1 x2 y []).map code =
      source x1 ++ [86,57] ++ Tag.copies l [39,40] ++ [0,0] ++ source x2 ++
        [60,57] ++ Tag.copies r [78,79] ++ source y := by
  simp [TagLoader.body1, map_sigma, map_pow, code, List.append_assoc]

theorem map_form1 (x1 x2 y : List Bool) (l r : Nat) :
    (TagLoader.form1 l r x1 x2 y).map code = start x1 x2 y l r := by
  have h := map_body x1 x2 y l r
  simp only [TagLoader.form1, List.map_cons, h, start, code]
  simp [List.append_assoc]

theorem map_target (l r : Nat) : (TagLoader.target l r).map code = released l r := by
  simp [TagLoader.target, released, replicate_pair, code, List.append_assoc]

/-- One pair of sweeps scans all three streams, doubles both counters and
adds the two carries. The last carry decides whether to trim. -/
theorem quiet_double_sweep (x1 x2 y : List Bool) (l r : Nat) :
    let u := scanBits false x1
    let v := scanBits u.2 x2
    let z := scanBits v.2 y
    Quiet (start x1 x2 y l r)
      (Tag.trim (!z.2) (start u.1 v.1 z.1 (2*l+u.2.toNat) (2*r+v.2.toNat))) := by
  simp only [scanBits_eq]
  have h1 := quiet_of_abstract (TagLoader.run_sweep1 l r x1 x2 y)
  obtain ⟨n,_,h2⟩ := TagLoader.run_sweep2 l r x1 x2 y
  have h2' := quiet_of_abstract h2
  rw [map_form1] at h1
  refine Quiet.trans h1 ?_
  have e1 : (TagLoader.carry false x1).toNat + 2*l = 2*l + (TagLoader.carry false x1).toNat :=
    Nat.add_comm _ _
  have e2 : (TagLoader.carry (TagLoader.carry false x1) x2).toNat + 2*r =
      2*r + (TagLoader.carry (TagLoader.carry false x1) x2).toNat := Nat.add_comm _ _
  have body := map_body (TagLoader.pxor false x1) (TagLoader.pxor (TagLoader.carry false x1) x2)
    (TagLoader.pxor (TagLoader.carry (TagLoader.carry false x1) x2) y)
    (2*l + (TagLoader.carry false x1).toNat)
    (2*r + (TagLoader.carry (TagLoader.carry false x1) x2).toNat)
  cases hz : TagLoader.carry (TagLoader.carry (TagLoader.carry false x1) x2) y
  · rw [hz] at h2'
    simp only [Bool.false_eq_true, if_false, TagLoader.after, List.map_cons, e1, e2, body] at h2'
    simpa [Tag.trim, start, code, List.append_assoc] using h2'
  · rw [hz] at h2'
    simp only [if_true, TagLoader.after, List.map_cons, e1, e2, body] at h2'
    simpa [Tag.trim, start, code, List.append_assoc] using h2'

theorem quiet_release_sweep (x1 x2 y : List Bool) (l r : Nat) :
    Quiet (start x1 x2 y l r).tail (released l r) := by
  obtain ⟨n,_,h⟩ := TagLoader.run_release l r x1 x2 y
  have h' := quiet_of_abstract h
  rw [map_target, List.map_cons, map_body] at h'
  simpa [start, code, List.append_assoc] using h'

theorem double_sweep (x1 x2 y : List Bool) (l r : Nat) :
    let u := scanBits false x1
    let v := scanBits u.2 x2
    let z := scanBits v.2 y
    Tag.Runs prod (start x1 x2 y l r)
      (Tag.trim (!z.2) (start u.1 v.1 z.1 (2*l+u.2.toNat) (2*r+v.2.toNat))) :=
  (quiet_double_sweep x1 x2 y l r).runs

theorem release_sweep (x1 x2 y : List Bool) (l r : Nat) :
    Tag.Runs prod (start x1 x2 y l r).tail (released l r) :=
  (quiet_release_sweep x1 x2 y l r).runs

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
