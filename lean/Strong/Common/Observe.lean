import Launch
namespace CA.Board.Program
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller
open CA.Echo
variable (P : Program)

theorem change_time (n : Nat) : P.checkAt (n+1)=2*P.checkAt n := by
  simp only [checkAt,double]

theorem late (n : Nat) : 2^P.m < P.checkAt n := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (Nat.le_add_right P.m n)
  have pos := Nat.two_pow_pos P.m
  unfold checkAt start
  omega

theorem edge (n : Nat) (arm : armed (E P (P.checkAt n))) : v16 (E P (P.checkAt n))=true := by
  let t := P.checkAt n
  have pos : 0<t := Nat.lt_of_le_of_lt (Nat.zero_le _) (P.late n)
  have on := (Hardware.Live.pulse P.z P.m n t (Nat.le_refl _) (by change t < 2*t; omega)).mpr rfl
  simp [node_edge,arm.1,arm.2,P.clock _ pos,on,t]

theorem clear (n : Nat) : Clean (E P) (P.checkAt n) (P.checkAt n) := by
  intro q l h
  have := P.late n
  have off := mt (Hardware.Live.pulse P.z P.m n q (Nat.le_of_lt l)
    (by change q<2*P.checkAt n; omega)).mp (Ne.symm (Nat.ne_of_lt l))
  simp [P.first,show q≠2^P.m by omega,P.clock q (by omega),Bool.eq_false_iff.mpr off]

theorem residue (n : Nat) : P.checkAt n%3≠0 := by
  unfold checkAt
  rw [←double,start,power_phase]
  split <;> decide

theorem short (size : P.Size) (n : Nat) :
    3*stretch n (frame P.x n).row.length < P.checkAt n := by
  rw [size_frame,stretch,checkAt]
  have f := room (m:=P.m) (s:=P.x.row.length) (L:=6) size n
  omega

theorem see (size : P.Size) (rows : P.rows=written P.x) (n : Nat)
    (live : running P.x n=true) (a : armed (E P (P.checkAt n)))
    (go : v107 (E P (P.checkAt n))=true) :
    ∃ u v w : Sample, sequence (E P) (P.checkAt n+3)
      (stretch n (frame P.x n).row.length-1) =
       List.replicate (2*n+1) none ++ packet (frame P.x n).row ++ [u,v,w] := by
  have row : P.rows n=(frame P.x n).row := by simp [rows,written,live]
  have len : (P.rows n).length=P.x.row.length+2*n := by rw [row,size_frame]
  unfold Size at size
  obtain ⟨u,v,w,all⟩ := Stream15.receive size P.rows n len
  refine ⟨u,v,w,?_⟩
  rw [←Physical.incoming_eq P.z size,Physical.scan,row] at all
  let t := P.checkAt n
  let k := stretch n (frame P.x n).row.length-1
  have short := P.short size n
  have time : 3*(k+1)<t := by unfold k; unfold stretch at *; unfold t; omega
  have count : 2*(n+1)+(P.x.row.length+2*n)+3=k+1 := by
    unfold k stretch; rw [size_frame]; omega
  rw [count,samples,show 2*(n+1)=(2*n+1)+1 by omega,List.replicate_succ,
    List.cons_append,List.cons_append,List.cons.injEq] at all
  refine Eq.trans ?_ all.2
  apply Physical.samples_eq
  intro i hi
  change i<k at hi
  let q := t+3+3*i
  have h : t<q ∧ q<2*t := by unfold q; omega
  have sel := (after_edge (E P) P.next P.phases t t (P.clear n) a go q h.1 (by omega)).2
  apply P.response n q (Nat.le_of_lt h.1) (by unfold t checkAt at h; omega)
  · change q%3=t%3; unfold q; omega
  · rw [sel,show q%3=P.checkAt n%3 by change q%3=t%3; unfold q; omega]

#print axioms see
end CA.Board.Program
