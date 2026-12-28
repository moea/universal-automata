import Encoding
namespace CA.Board
open Stream15 Stream15.Controller Rule54Lean Tag SourceMachine

abbrev Stream := Nat → Env
def Recurs (e : Stream) := ∀ j, follows (e j) (e (j+1))
def rhythm (e : Stream) (q n : Nat) := ∀ i<3*n,
  e (q+i) 48=false ∧ v16 (e (q+i))=false ∧ v358 (e (q+i))=decide (i%3=0)
def sequence (e : Stream) (q n : Nat) :=
  samples (fun t => sampled (e t)) q n
def atSlot (xs : List Sample) (i : Nat) : Sample :=
  if i%3=0 then xs.getD (i/3) none else none

theorem skip3 (x : Sample) (xs : List Sample) (i : Nat) :
    atSlot (x::xs) (i+3) = atSlot xs i := by
  unfold atSlot
  rw [show (i+3)%3=i%3 by omega,show (i+3)/3=i/3+1 by omega]; rfl

theorem segment (e : Stream) (h : Recurs e) (c : Core) (q n : Nat)
    (rep : Enc (e q) c) (r : rhythm e q n) :
    let t := transduce c (sequence e q n)
    Enc (e (q+3*n)) t.1 ∧
      ∀ i<3*n, command (e (q+i)) = outputs (atSlot t.2 i) := by
  induction n generalizing c q with
  | zero =>
    exact ⟨rep,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨a,b,d⟩ := r 0 (by omega)
    have v := step_data (h q) a rep b d
    obtain ⟨a1,b1,d1⟩ := r 1 (by omega)
    have v1 := copy (h (q+1)) a1 v.1 b1 d1
    obtain ⟨a2,b2,d2⟩ := r 2 (by omega)
    have v2 := copy (h (q+2)) a2 v1.1 b2 d2
    have sub : rhythm e (q+3) n := by
      intro i hi
      rw [show q+3+i=q+(i+3) by omega,←show (i+3)%3=i%3 by omega]
      exact r (i+3) (by omega)
    have rest := ih _ (q+3) v2.1 sub
    have z : sequence e q (n+1) = sampled (e q) :: sequence e (q+3) n := rfl
    rw [z,transduce,show q+3*(n+1)=q+3+3*n by omega]
    refine ⟨rest.1,?_⟩
    intro i hi
    by_cases small : i<3
    · rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · exact v.2
      · exact v1.2
      · exact v2.2
    dsimp only
    rw [show i=i-3+3 by omega,skip3,show q+(i-3+3)=q+3+(i-3) by omega]
    exact rest.2 _ (by omega)

theorem waiting (e : Stream) (h : Recurs e) (q n : Nat) (c : Core)
    (done : c.s=.done) (rep : Enc (e q) c)
    (off : ∀ i<n, e (q+i) 48=false ∧ v16 (e (q+i))=false) :
    Enc (e (q+n)) c ∧ ∀ i<n, command (e (q+i)) = outputs none := by
  induction n generalizing q with
  | zero => exact ⟨rep,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := off 0 (by omega)
    have next : Enc (e (q+1)) c ∧ command (e q)=outputs none := by
      cases s : v358 (e q) with
      | false => exact copy (h q) a rep b s
      | true =>
        have x := step_data (h q) a rep b s
        rcases c with ⟨head,d,status⟩
        change status=.done at done
        subst status
        exact x
    have r := ih (q+1) next.1 (by
      intro i hi
      rw [show q+1+i=q+(i+1) by omega]
      exact off (i+1) (by omega))
    rw [show q+(n+1)=q+1+n by omega]
    refine ⟨r.1,?_⟩
    intro i hi
    cases i with
    | zero => exact next.2
    | succ i =>
      rw [show q+(i+1)=q+1+i by omega]
      exact r.2 i (by omega)

theorem frame_done (ins : Tag.Move State)
    (row : List Letter) (ne : row≠[])
    (g : Nat) (a b d : Sample) :
    let init : Core := ⟨⟨ins.next,false⟩,ins.dir,.wait ins.write⟩
    transduce init (List.replicate g none ++ packet row ++ [a,b,d]) =
      (⟨⟨ins.next,take ins.dir (row.headD zero)⟩,ins.dir,.done⟩,
        List.replicate g none ++ none::packet (sweep ins.dir ins.write row)) := by
  intro init
  have eq := protocol init (List.replicate g none ++ packet row ++ [a,b,d])
  rw [head_latch _ _ ne] at eq
  dsimp only at eq
  have t := Stream15.control ins.dir ins.write row ne g a b d
  have r := eq.2.1.trans t
  generalize transduce init _ = res at r eq ⊢
  rcases res with ⟨⟨⟨x,y⟩,dir,mode⟩,out⟩
  simp only [init,Prod.mk.injEq,enters,ite_true,Bool.false_and,Bool.or_false] at r eq
  rw [eq.1.1,eq.1.2,eq.2.2,r.1,r.2]

#print axioms segment
#print axioms waiting
#print axioms frame_done
end CA.Board
