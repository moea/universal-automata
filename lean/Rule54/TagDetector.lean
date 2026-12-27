import Rule54Lean.SourceQueue
import Rule54Lean.U15Universal

/-! Strengthen the two sweeps in Rule54Lean.Tag by tracking the head of
each individual deletion. A deleted second letter never triggers a signal. -/
namespace Detector
open Rule54Lean Tag SourceMachine

abbrev marker : Symbol := .col .head 9 true
abbrev prod := production u15

/-- A sequence in which the first letter of each deletion differs from marker. -/
inductive Clear : List Symbol → List Symbol → Prop where
  | done (xs) : Clear xs xs
  | pop {a b xs ys} : a ≠ marker → Clear (xs ++ prod a) ys → Clear (a::b::xs) ys

theorem Clear.trans {u v w} (h : Clear u v) (g : Clear v w) : Clear u w := by
  induction h with
  | done => exact g
  | pop a _ ih => exact .pop a (ih g)

private theorem rest (xs acc : List Symbol) (ne : acc ≠ []) (ok : marker ∉ xs) :
    Clear (xs ++ acc) (trim (phase true xs) (acc ++ emit prod true xs)) := by
  match xs with
  | [] => simpa [trim, phase, emit] using Clear.done acc
  | [a] =>
    cases acc with
    | nil => contradiction
    | cons b bs =>
      apply Clear.pop (by intro e; simp [e] at ok)
      simp [trim, phase, emit, Clear.done]
  | a::b::xs =>
    apply Clear.pop (by intro e; simp [e] at ok)
    simpa [phase, emit, List.append_assoc] using
      rest xs (acc ++ prod a) (by simp [ne]) (by simp at ok; exact ok.2.2)
termination_by xs.length

private theorem sweepClear {a : Symbol} {xs : List Symbol}
    (hp : prod a ≠ []) (ne : xs ≠ []) (ok : marker ∉ a::xs) :
    Clear (a::xs) (trim (phase true (a::xs)) (emit prod true (a::xs))) := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    apply Clear.pop (by intro e; simp [e] at ok)
    simpa [phase, emit] using rest xs (prod a) hp (by simp at ok; exact ok.2.2)

private theorem noCopies {w : List Symbol} (n : Nat) (ok : marker ∉ w) :
    marker ∉ copies n w := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ok, ih]

theorem first (i : State) (b rail : Bool) (l r : Nat) :
    Clear (encoding i b rail l r) (midway i b l r) := by
  have out : trim (phase true (encoding i b rail l r))
      (emit prod true (encoding i b rail l r)) = midway i b l r := by
    cases b <;> cases rail <;>
      simp [encoding, midway, emit_copies_pair, emit, phase, single, prod, production, colors, trim]
  rw [←out, encoding_eq_plain]
  unfold plain
  apply sweepClear (by simp [prod, production, colors]) (by simp)
  simp [marker]

private theorem add (n k : Nat) (x : Symbol) :
    List.replicate (n+k) x = List.replicate n x ++ List.replicate k x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private theorem reps (n k : Nat) (x : Symbol) :
    copies n (List.replicate k x) = List.replicate (k*n) x := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, ih, ←add, Nat.mul_succ, Nat.add_comm]

theorem second (i : State) (b : Bool) (l r : Nat) (t : Move State)
    (ht : u15 i b = some t) : Clear (midway i b l r) (tapeNext t l r) := by
  have head : (Letter.col .head i b : Symbol) ≠ marker := by
    intro e
    cases e
    contradiction
  have hp : prod (.col .head i b) ≠ [] := by
    rcases t with ⟨w,d,j⟩
    cases d <;> cases b <;> simp [prod, production, ht, heads]
  have clean : Clear (midway i b l r)
      (trim (phase true (midway i b l r)) (emit prod true (midway i b l r))) := by
    have hl := noCopies (w:=colors .left i) l (by simp [colors,marker])
    have hr := noCopies (w:=colors .right i) r (by simp [colors,marker])
    rw [show midway i b l r = .col .head i b ::
        (single b (.col .head i false) ++ copies l (colors .left i) ++
        [.guard,.guard] ++ copies r (colors .right i)) by
          cases b <;> simp [midway, colors, single]]
    apply sweepClear hp (by simp)
    simp [Ne.symm head, hl, hr]
    cases b <;> simp [single,marker]
  apply clean.trans
  have one (n : Nat) (a : Symbol) : copies n [a] = List.replicate n a := by
    simpa using reps n 1 a
  have four (n : Nat) (a : Symbol) : copies n [a,a,a,a] = List.replicate (4*n) a := reps n 4 a
  have half (n : Nat) : 2*(n/2)+(lowbit n).toNat=n := by
    by_cases h : n%2=1 <;> simp [lowbit,h] <;> omega
  have last (n : Nat) (a : Symbol) :
      List.replicate (n+2) a = List.replicate n a ++ [a,a] := add n 2 a
  rcases t with ⟨w,d,j⟩
  cases d <;> cases w <;> cases b <;>
    simp [tapeNext, encoding_eq_plain, half, plain, midway, colors, phase, emit,
      emit_copies_pair, prod, production, ht, heads, doubles, trim, one, four,
      Nat.mul_add, ← Nat.mul_assoc, List.replicate_succ, Clear.done]
  all_goals
    apply Clear.pop (by simp [marker])
    simp [prod, production, List.append_assoc, ←last, List.replicate_succ, Clear.done]

theorem at_halt {x : Config State} (h : tmStep u15 x = none) (rail : Bool) :
    ∃ b xs, Clear (x.word rail) (marker::b::xs) := by
  have hm := u15_unique_halt x.state x.bit
  have e : u15 x.state x.bit = none := by simpa [tmStep] using h
  rw [e] at hm
  simp at hm
  have hc := first x.state x.bit rail x.left x.right
  unfold Config.word
  rw [hm.1, hm.2] at hc ⊢
  exact ⟨_,_,hc⟩

end Detector
