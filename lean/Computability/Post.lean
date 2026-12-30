import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Computability.PostTuringMachine
import Rule54Lean.U15Universal

/-! # From binary Post machines to the machines of the schedules

A move preserves the scanned bit. A stationary write uses two moves, first
right and then left, preserving the neighbouring bit. The extra control
bit records the second half of this operation. Only a finite support of
the Post machine needs to be numbered. -/

namespace CA.Effective
open Rule54Lean Tag SourceMachine U15Universal

/-- The input word starts under the head, with blanks to the left. -/
def inputTape (xs : List Bool) : Tape := ⟨[], xs.headI, xs.tail⟩

/-- Mathlib takes the quotient of lists by trailing blanks. -/
private def view (t : Tape) : Turing.Tape Bool :=
  ⟨t.head, .mk t.left, .mk t.right⟩

private def direction : Turing.Dir → Dir
  | .left => .left
  | .right => .right

private theorem view_move (t : Tape) (d : Turing.Dir) :
    view (moveHead t (direction d)) = (view t).move d := by
  rcases t with ⟨l,b,r⟩
  cases d
  · cases l <;> rfl
  · cases r <;> rfl

private theorem stops_iff {X : Type} (f : X → Option X) (x : X) :
    (∃ n, StopsIn f n x) ↔ (Turing.eval f x).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n,h⟩
    induction h with
    | stop h => exact ⟨_, Turing.mem_eval.mpr ⟨.refl,h⟩⟩
    | more h _ ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨reach,halt⟩ := Turing.mem_eval.mp hy
      exact ⟨y,Turing.mem_eval.mpr ⟨reach.head h,halt⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨reach,halt⟩ := Turing.mem_eval.mp hy
    refine Relation.ReflTransGen.head_induction_on reach ⟨0,.stop halt⟩ ?_
    rintro _ _ h _ ⟨k,hk⟩
    exact ⟨_,.more h hk⟩

variable {Λ : Type} [Inhabited Λ] {S : Finset Λ} {n : ℕ}

private noncomputable def postTable (M : Turing.TM0.Machine Bool Λ)
    (e : (↥S × Bool) ≃ Fin n) : Machine (Fin n) := by
  classical
  exact fun i b =>
    let (q,back) := e.symm i
    if back then some ⟨b,.left,e (q,false)⟩
    else (M q.val b).map fun (q',act) =>
      let p : ↥S := if h : q' ∈ S then ⟨q',h⟩ else q
      match act with
      | .move d => ⟨b,direction d,e (p,false)⟩
      | .write a => ⟨a,.right,e (p,true)⟩

private def related (e : (↥S × Bool) ≃ Fin n) (c : Turing.TM0.Cfg Bool Λ)
    (z : Fin n × Tape) : Prop :=
  ∃ q : ↥S, c = ⟨q.val,view z.2⟩ ∧ z.1 = e (q,false)

private theorem post_simulation (M : Turing.TM0.Machine Bool Λ)
    (hs : Turing.TM0.Supports M ↑S) (e : (↥S × Bool) ≃ Fin n) :
    Turing.Respects (Turing.TM0.step M) (sourceStep (postTable M e)) (related e) := by
  rintro _ ⟨i,t⟩ ⟨q,rfl,hi⟩
  change i = e (q,false) at hi
  subst i
  simp only [Turing.TM0.step, show (view t).head = t.head from rfl]
  cases h : M q.val t.head with
  | none => simp [sourceStep, postTable, h]
  | some qa =>
    rcases qa with ⟨q',act⟩
    have hq : q' ∈ S := hs.2 h q.property
    let p : ↥S := ⟨q',hq⟩
    cases act with
    | move d =>
      refine ⟨(e (p,false),moveHead t (direction d)), ⟨p,?_,rfl⟩, .single ?_⟩
      · simp [view_move,p]
      · simp [sourceStep, postTable, h, hq, p, writeCell]
    | write a =>
      let u := moveHead (writeCell t a) .right
      refine ⟨(e (p,false),moveHead u .left), ⟨p,?_,rfl⟩,
        Relation.TransGen.tail (b := (e (p,true),u)) (.single ?_) ?_⟩
      · have hv : view (moveHead u .left) = (view t).write a := by
          change view (moveHead (moveHead _ (direction .right)) (direction .left)) = _
          rw [view_move,view_move,Turing.Tape.move_right_left]
          rfl
        simp [hv,p]
      · simp [sourceStep, postTable, h, hq, p, u]
      · simp [sourceStep, postTable, writeCell]

/-- One finite table and start state work on every input word. -/
theorem of_post (M : Turing.TM0.Machine Bool Λ) (hs : Turing.TM0.Supports M ↑S) :
    ∃ (n : ℕ) (A : Machine (Fin n)) (q : Fin n), ∀ xs : List Bool,
      (Turing.TM0.eval M xs).Dom ↔ ∃ k, StopsIn (sourceStep A) k (q,inputTape xs) := by
  let e := Fintype.equivFin (↥S × Bool)
  let q : ↥S := ⟨default,hs.1⟩
  refine ⟨_,postTable M e,e (q,false),fun xs => ?_⟩
  rw [stops_iff]
  have hr : related e (Turing.TM0.init xs) (e (q,false),inputTape xs) :=
    ⟨q,by cases xs <;> rfl,rfl⟩
  exact (Turing.tr_eval_dom (post_simulation M hs e) hr).symm

end CA.Effective
