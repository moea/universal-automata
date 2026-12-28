import Series
namespace CA.Board
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller
open Echo

variable (e : Stream)
def Phase := ∀ q, e q 2=decide (q%3=1) ∧ e q 3=decide (q%3=2)
def Clean (t n : Nat) :=
  ∀ j, t<j → j<t+n → e j 48=false ∧ e j 49=true

theorem phase_of (h : Recurs e) (p : e 0 2=false) (q : e 0 3=false) : Phase e := by
  intro i
  induction i with
  | zero => exact ⟨p,q⟩
  | succ i ih => exact schedule (h i) _ ih.1 ih.2

theorem after_edge (h : Recurs e) (phase : Phase e) (t n : Nat)
    (clear : Clean e t n) (active : armed (e t)) (go : v107 (e t)=true)
    (j : Nat) (l : t<j) (r : j≤t+n) :
    armed (e j) ∧ e j 11=decide (t%3=2) := by
  induction j with
  | zero => omega
  | succ i ih =>
    have yes : v98 (e t)=false := by
      rw [node_begin,Bool.and_eq_true,Bool.not_eq_true'] at go
      exact go.2
    unfold armed at *
    rw [h i 4 (by decide) (by decide),h i 5 (by decide) (by decide),
      h i 11 (by decide) (by decide),reg_armed,reg_stopped,reg_dest2]
    obtain ⟨a,b⟩ := active
    by_cases first : i=t
    · subst i; simp [a,b,go,yes,(phase t).2]
    obtain ⟨⟨one,two⟩,dst⟩ := ih (by omega) (by omega)
    have off : v16 (e i)=false := by simp [node_edge,(clear i (by omega) (by omega)).2]
    simp [one,two,dst,node_begin,node_halt,off]

theorem normal (h : Recurs e) (phase : Phase e) (t n : Nat)
    (clear : Clean e t n) (active : armed (e t)) (go : v107 (e t)=true)
    (nz : t%3≠0) (j : Nat) (l : t<j) (r : j<t+n) :
    e j 48=false ∧ v16 (e j)=false ∧ v358 (e j)=decide (j%3=t%3) := by
  obtain ⟨hdr,off⟩ := clear j l r
  have no : v16 (e j)=false := by simp [node_edge,off]
  obtain ⟨⟨a,b⟩,dst⟩ := after_edge e h phase t n clear active go j l (by omega)
  refine ⟨hdr,no,?_⟩
  rw [node_listen,a,b,no,dst,(phase j).1,(phase j).2]
  rcases (show t%3=1 ∨ t%3=2 by omega) with p|p <;> simp [p]

def stretch (n s : Nat) := 2*(n+1)+s+3

theorem sweep_window (h : Recurs e) (phase : Phase e) (t n : Nat)
    (clear : Clean e t t) (active : armed (e t)) (go : v107 (e t)=true)
    (nz : t%3≠0) (ins : Tag.Move State) (xs : List Stream15.Letter) (ne : xs≠[])
    (init : Enc (e (t+1)) ⟨⟨ins.next,false⟩,ins.dir,.wait ins.write⟩)
    (small : 3*stretch n xs.length<t)
    (input : ∃ a b c : Sample, sequence e (t+3) (stretch n xs.length-1) =
       List.replicate (2*n+1) none ++ packet xs ++ [a,b,c]) :
    let row := sweep ins.dir ins.write xs
    let out := List.replicate (2*(n+1)) none ++ none :: packet row
    let y : Core := ⟨⟨ins.next,take ins.dir (xs.headD zero)⟩,ins.dir,.done⟩
    Enc (e (2*t)) y ∧
      ∀ i<t, 0<i → command (e (t+i))=outputs (atSlot out i) := by
  intro row out y
  let m := stretch n xs.length-1
  have len : stretch n xs.length=m+1 := by unfold m stretch; omega
  have base : 3+3*m<t := by omega
  have one := normal e h phase t t clear active go nz (t+1) (by omega) (by omega)
  have two := normal e h phase t t clear active go nz (t+2) (by omega) (by omega)
  have v := copy (h _) one.1 init one.2.1
    (one.2.2.trans (decide_eq_false (by omega)))
  have w := copy (h (t+2)) two.1 v.1 two.2.1
    (two.2.2.trans (decide_eq_false (by omega)))
  have beat : rhythm e (t+3) m := by
    intro i hi
    have step := normal e h phase t t clear active go nz (t+3+i) (by omega) (by omega)
    refine ⟨step.1,step.2.1,step.2.2.trans ?_⟩
    apply Bool.eq_iff_iff.mpr; simp; omega
  have block := segment e h _ _ m w.1 beat
  obtain ⟨a,b,c,read⟩ := input
  have eq : 2*(n+1)=(2*n+1)+1 := by omega
  have rest : sequence e (t+3) m=List.replicate (2*n+1) none ++ packet xs ++ [a,b,c] := read
  dsimp only at block
  rw [rest,frame_done ins xs ne] at block
  have tail := waiting e h (t+3+3*m) (t-(3+3*m)) y rfl block.1 (by
    intro i hi
    have k := normal e h phase t t clear active go nz (t+3+3*m+i) (by omega) (by omega)
    exact ⟨k.1,k.2.1⟩)
  have form : out = none::(List.replicate (2*n+1) none ++ none :: packet row) := by
    unfold out; rw [eq,List.replicate_succ,List.cons_append]
  rw [show t+3+3*m+(t-(3+3*m))=2*t by omega] at tail
  refine ⟨tail.1,?_⟩
  intro i hi lo
  by_cases early : i<3
  · rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · exact v.2
    · exact w.2
  by_cases inside : i<3+3*m
  · rw [form,show i=i-3+3 by omega,skip3,show t+(i-3+3)=t+3+(i-3) by omega]
    exact block.2 _ (by omega)
  have end1 : out.length=stretch n xs.length := by
    unfold out row stretch
    rw [List.length_append,List.length_replicate,List.length_cons,size_packet,size_sweep]
    omega
  have skip : atSlot out i = none := by
    unfold atSlot
    split
    · simp [List.getD,List.getElem?_eq_none (show out.length ≤ i/3 by omega)]
    · rfl
  rw [skip,show t+i=t+3+3*m+(i-(3+3*m)) by omega]
  exact tail.2 _ (by omega)

#print axioms sweep_window
end CA.Board
