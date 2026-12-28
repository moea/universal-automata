import Observe
namespace CA.Board.Program
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller CA.Echo
variable (P : Program)

def hit (n : Nat) := running P.x n=true ∧ advance (frame P.x n)=none
def trainAt (n i : Nat) := atSlot
  (List.replicate (2*(n+1)) none ++ none :: packet (P.rows (n+1))) i

structure Window (n : Nat) : Prop where
  step : P.Ready (n+1)
  fires : out_halt (E P (P.checkAt n))=true ↔ P.hit n
  data : ∀ i<P.checkAt n, command (E P (P.checkAt n+i))=outputs (P.trainAt n i)
  dest : ∀ i<P.checkAt n, P.trainAt n i ≠ none →
    E P (P.checkAt n+i) 11=decide (P.checkAt n%3=2)

theorem train0 (n : Nat) : P.trainAt n 0=none := by
  rw [trainAt,show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.cons_append]
  rfl

theorem dead (rows : P.rows=written P.x) (n : Nat)
    (off : running P.x (n+1)=false)
    (fire : out_halt (E P (P.checkAt n))=true ↔ P.hit n)
    (out : command (E P (P.checkAt n))=outputs none)
    (shut : E P (P.checkAt n+1) 5=true) : P.Window n := by
  have persist (q : Nat) (l : P.checkAt n<q) : E P q 5=true := by
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases eq : P.checkAt n=q
      · rw [←eq]; exact shut
      rw [P.next q _ (by decide) (by decide),reg_stopped,ih (by omega)]
      rfl
  have blank (i : Nat) : P.trainAt n i=none := by
    simp only [trainAt,rows,written,off,Bool.false_eq_true,ite_false,packet,atSlot]
    rw [←List.replicate_succ']
    split
    · simp [List.getD,List.getElem?_replicate]; split <;> rfl
    · rfl
  refine ⟨?_,fire,?_,fun i _ ne => (ne (blank i)).elim⟩
  · rw [Ready,off,if_neg (by decide),change_time]
    apply persist
    have : 0<P.checkAt n := Nat.lt_of_le_of_lt (Nat.zero_le _) (P.late n)
    omega
  intro i _
  rw [blank]
  cases i with
  | zero => exact out
  | succ i => exact (sound_sleep (persist _ (by omega))).2

theorem one (size : P.Size) (rows : P.rows=written P.x) (n : Nat) (ready : P.Ready n) :
    P.Window n := by
  let t := P.checkAt n
  have later : E P t 48=false := by
    rw [P.first,decide_eq_false (Ne.symm (Nat.ne_of_lt (P.late n)))]
  unfold Ready at ready
  split at ready
  case isFalse off =>
    have sleep := sound_sleep ready
    exact P.dead rows n (by simp [running,Bool.eq_false_iff.mpr off])
      (by simp [hit,off,sleep.1]) sleep.2 (by
        rw [P.next t _ (by decide) (by decide),reg_stopped,ready]; rfl)
  rename_i live
  obtain ⟨arm,d,rep⟩ := ready
  have on := P.edge n arm
  have fire : out_halt (E P t)=true ↔
      u15 (frame P.x n).state (frame P.x n).bit=none := action_of _ _ rep rfl on
  have exactFire : out_halt (E P t)=true ↔ P.hit n := by
    rw [fire,hit,advance]; simp [live]
  cases instr : u15 (frame P.x n).state (frame P.x n).bit with
  | none =>
    have stop : v98 (E P t)=true := fire.mpr instr
    exact P.dead rows n (by simp [running,advance,instr]) exactFire
      (quiet (by simp [node_listen,on]))
      (by rw [P.next t _ (by decide) (by decide),reg_stopped,stop,Bool.or_true])
  | some ins =>
    have go : v107 (E P t)=true := by
      have off : v98 (E P t)=false := Bool.eq_false_iff.mpr (mt fire.mp (by rw [instr]; simp))
      rw [node_begin,on,off]; rfl
    have up : running P.x (n+1)=true := by simp [running,live,advance,instr]
    have update : frame P.x (n+1) =
        ⟨ins.next,take ins.dir ((frame P.x n).row.headD zero),
         sweep ins.dir ins.write (frame P.x n).row⟩ := by
      rw [Hardware.next_frame,Stream15.after,advance,instr]; rfl
    have ne : (frame P.x n).row≠[] := by
      have z := size_frame P.x n
      have := P.pos
      intro h; rw [h,List.length_nil] at z; omega
    have init := reset (P.next t) later rep rfl on ins instr
    have k := sweep_window (E P) P.next P.phases t n (P.clear n) arm go (P.residue n)
      ins (frame P.x n).row ne init.1 (P.short size n) (P.see size rows n live arm go)
    have g := after_edge (E P) P.next P.phases t t (P.clear n) arm go
    refine ⟨?_,exactFire,?_,?_⟩
    · rw [Ready,up,if_pos rfl,change_time,update]
      have pos : 0<t := Nat.lt_of_le_of_lt (Nat.zero_le _) (P.late n)
      exact ⟨(g (2*t) (by omega) (by omega)).1,ins.dir,k.1⟩
    · intro i hi
      by_cases z : i=0
      · rw [z,P.train0]; exact init.2
      simp only [trainAt,rows,written,up,ite_true,update]
      exact k.2 i hi (Nat.pos_of_ne_zero z)
    intro i hi ne
    have nz : i≠0 := fun eq => ne (eq ▸ P.train0 n)
    exact (g (t+i) (by omega) (by unfold t; omega)).2

theorem valid (size : P.Size) (rows : P.rows=written P.x) (n : Nat) : P.Window n := by
  induction n with
  | zero => exact P.one size rows _ P.launch.1
  | succ n ih => exact P.one size rows _ ih.step

#print axioms valid
end CA.Board.Program
