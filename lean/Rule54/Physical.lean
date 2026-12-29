import ReadPhase
import Rule54Lean.UniversalCheckpoint

/-! The entire orbit, from the initial trigger to arbitrary times.
Only the two finite collision manifests are hypotheses in this module. -/
namespace Detector
open Rule54 Rule54Lean Manifest Encounters WriterGrid Route
open Checkpoint (stripSites)
open Program (bank)

private theorem initial (u : List Bool) : Covered u 0 8454129 := by
  let s := Grid.initialSites Stations.cycle u
  let i : Int := u.length + 1
  let a := origin i - 8388608
  have g : Grid.Parked s := Grid.actual_parked u
  have len : (E 2).length=14 := by decide
  have gap (x : Int) (l : a-2 ≤ x) (h : x ≤ a+8388593+(E 2).length) :
      Grid.row s x=13 := by
    have width := g.width (i-1)
    apply Grid.clearGap s g (i-1) x <;>
      simp only [a,origin,Grid.origin,Grid.P,Layout.P] at l h ⊢ <;> omega
  have move (d : Nat) (le : d≤8388593) :
      bank.orbit u d = Track.overlay (Track.solo (a+d) (E 2)) (Grid.row s) := by
    rw [Bank.orbit,same_cycle,Grid.actual_overlay,←Trajectory.grouped]
    exact Grid.east_coast s g a (E 2) d (Signals.eastMove (B 2))
      (fun x l h => gap x l (by omega))
  intro d hd
  rw [Nat.zero_add]
  by_cases early : d≤8388593
  · rw [move d early,overlay_eq (fun x l h => gap x (by omega) (by omega))]
    exact .eastward (idle_gap g) (by decide)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8388593≤d)
  rw [history,move _ (by decide),Trajectory.grouped]
  exact .localStep (quiet_at g i (by dsimp [a];omega) (by dsimp [a];omega)) (by omega)

private theorem clearPath {s v : Sites} {e z : Located} {es j}
    (path : SignedPath e es z) (gaps : GapTrace s e.slot es v j) : ClearPath s e es := by
  induction path generalizing s with
  | nil => trivial
  | cons direction _ ih =>
    cases gaps with
    | cons _ gap rest => exact ⟨⟨direction,gap⟩,ih rest⟩

private theorem ready_boundary (s : Strip) : Ready (boundary s) := by
  obtain ⟨p,eq,support⟩ := active_has_port
  have same : p=activeP := port_injective eq
  subst p
  have off : (boundary s).offset=0 := located_offset ..
  exact ⟨by omega,activeP,true,false,rfl,support,by rw [off]; exact active_flight⟩

private theorem at_boundary (s : Strip) : departure (stripSites s) (boundary s) = Checkpoint.row s := by
  simp only [departure,boundary,located_slot,located_offset,Int.natCast_zero,Int.add_zero]
  rfl

private theorem cleared {s : Strip} (buf : buffered s) (hv : s.valid)
    (ne : s.data ≠ []) : stripSites s (boundary s).slot = (boundary s).new := by
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ ne
  have lo := hv.2.1 m hm
  have hi := buf m hm
  change stripSites s (locate _ _).slot = []
  rw [located_slot,stripSites,if_neg (by omega),if_neg (by omega)]
  exact lookup_absent _ _ (fun m h => Int.ne_of_lt (buf m h))

/-- Time of the checkpoint after n complete reads. The default cases are
unreachable on seeded inputs, as shown in prefix_all. -/
def readTime (u : List Bool) : Nat → Nat
  | 0 => 8454129
  | n+1 => readTime u n +
    match schedule 0 (Encounters.start u) n with
    | none => 0
    | some (s,_) => match visit (clock 0 n) s with
      | none => 0
      | some (_,es) => elapsed (boundary s) es

def AtRead (u : List Bool) (n : Nat) : Prop :=
  ∃ s past, schedule 0 (Encounters.start u) n = some (s,past) ∧
    Grid.Parked (stripSites s) ∧ bank.orbit u (readTime u n) = Checkpoint.row s

def TimedRead (u : List Bool) (n : Nat) : Prop :=
  readTime u n < readTime u (n+1) ∧
  ((Bank.pop u n).2.head? = some true → CrossingDuring u n (readTime u n) (readTime u (n+1)))

/-- All physical history strictly before the checkpoint after n pops. -/
def Prefix (u : List Bool) (n : Nat) : Prop :=
  AtRead u n ∧ n ≤ readTime u n ∧ Covered u 0 (readTime u n) ∧ ∀ i < n, TimedRead u i

private theorem init_prefix (x : SourceMachine.State) (tape : SourceMachine.Tape) :
    Prefix (Stations.seed x tape) 0 := by
  let u := Stations.seed x tape
  refine ⟨⟨Encounters.start u,[],rfl,?_,?_⟩,Nat.zero_le _,initial u,by simp⟩
  · rw [Checkpoint.start_sites]
    exact Grid.clear_parked _ (Grid.actual_parked u) _
  · have eq := Checkpoint.start_bits x tape
    change steps (4*8454129) (ungroup (Layout.initial Stations.cycle u)) =
      ungroup (Checkpoint.row (Encounters.start u)) at eq
    rw [steps_ungroup] at eq
    rw [Bank.orbit,same_cycle]
    simpa only [group_ungroup] using congrArg group eq

set_option maxHeartbeats 2500000 in
theorem prefix_all (T : TransportValid) (W : WritersValid)
    (x : SourceMachine.State) (tape : SourceMachine.Tape) (n : Nat) :
    Prefix (Stations.seed x tape) n := by
  let u := Stations.seed x tape
  induction n with
  | zero => exact init_prefix x tape
  | succ n ih =>
    let t := readTime u n
    obtain ⟨⟨s,past,reached,g,atTime⟩,le,earlier,previous⟩ := ih
    obtain ⟨s',past',run,hv,queue,left,_⟩ := from_input x tape n
    rw [reached] at run
    obtain ⟨rfl,rfl⟩ := Option.some.inj run
    have guard : 3≤(letters s).count true := by
      have h := Weighted.ones_run SourceMachine.codedRules (0,u) n
      have base : 3≤u.count true := Weighted.seed_ones _
      rw [queue] at h
      exact Nat.le_trans base h
    let p := clock 0 n
    obtain ⟨out,es,visitEq,_,_,_,cert⟩ := visit_once p s hv guard
    obtain ⟨bit,read,plan⟩ := classify (u:=u) hv left queue ⟨s,past,reached,rfl,rfl⟩ visitEq
    have buf := from_input_buffered x tape n s past reached
    have path := (pop_walk s out _ hv buf es visitEq).1
    have gaps := visit_clear s hv guard left out es visitEq
    have clear : ClearPath (stripSites s) (boundary s) es :=
      clearPath path (by rw [show (boundary s).slot=s.right-1 from located_slot ..];exact gaps)
    have single : schedule p s 1=some (out,es) := by simp [schedule,visitEq]
    have store := schedule_sites n 1 s hv guard left out es single
    obtain ⟨out',es',eq,_,_,_,chain⟩ := schedule_chain p s 1 hv guard
    rw [single] at eq
    obtain ⟨rfl,rfl⟩ := Option.some.inj eq
    have ports (f : Located) (hf : f∈es) : Ready f := by
      obtain ⟨sz,padOK⟩ := visit_offsets p s out es visitEq f hf
      obtain ⟨port,ef,support⟩ := visit_ports p s out es hv guard visitEq f hf
      obtain ⟨port',di,dout,ef',flight⟩ := visit_flights p s out es hv guard visitEq f hf f.offset sz padOK
      have same := port_injective (ef'.trans ef.symm)
      subst port'
      exact ⟨sz,port,di,dout,ef,support,flight⟩
    have blank := cleared buf hv (by intro e; simp [letters,e] at guard)
    have dep : bank.orbit u t = departure (stripSites s) (boundary s) := by
      rw [at_boundary]; exact atTime
    obtain ⟨covered,cross,parked⟩ := audit_route g (ready_boundary s) blank ports (cert T W)
      (w:=Y q) chain store clear plan dep
    obtain ⟨pos,endEq⟩ := physicalSweepExact T W x tape n s out past es reached visitEq
    let dur := elapsed (boundary s) es
    have tick : readTime u (n+1) = t+dur := by
      rw [readTime,reached]
      simp [show visit (clock 0 n) s = some (out,es) from visitEq,t,dur]
    have later : readTime u n < readTime u (n+1) := by
      rw [tick]
      exact Nat.lt_add_of_pos_right pos
    refine ⟨⟨out,past++es,?_,parked,?_⟩,Nat.lt_of_le_of_lt le later,?_,?_⟩
    · rw [Checkpoint.schedule_snoc,reached]
      simp [show visit (clock 0 n) s = some (out,es) from visitEq]
    · rw [tick,history,atTime,Trajectory.grouped]
      rw [Checkpoint.bits,Checkpoint.bits,steps_ungroup] at endEq
      simpa only [group_ungroup] using congrArg group endEq
    · rw [tick]
      apply earlier.join
      rw [Nat.zero_add]
      exact covered
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
      · subst i
        refine ⟨later,?_⟩
        rw [tick]
        intro h
        exact cross (Option.some.inj (read.symm.trans h))
      · exact previous i lt

/-- Both bounding checkpoints occur on the physical orbit. A one at
this index forces a crossing on this strip between these checkpoints. -/
theorem indexed_crossing (T : TransportValid) (W : WritersValid)
    (x : SourceMachine.State) (tape : SourceMachine.Tape) (n : Nat) :
    let u := Stations.seed x tape
    AtRead u n ∧ AtRead u (n+1) ∧ TimedRead u n := by
  obtain ⟨next,_,_,prior⟩ := prefix_all T W x tape (n+1)
  exact ⟨(prefix_all T W x tape n).1,next,prior n (Nat.lt_succ_self _)⟩

theorem geometry (T : TransportValid) (W : WritersValid)
    (x : SourceMachine.State) (tape : SourceMachine.Tape) :
    bank.Geometry (Stations.seed x tape) := by
  constructor
  · intro t
    obtain ⟨_,le,cover,_⟩ := prefix_all T W x tape (t+1)
    simpa only [Nat.zero_add] using cover t (by omega)
  · intro n h
    exact ((indexed_crossing T W x tape n).2.2.2 h).crossing

theorem compiled {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × SourceMachine.Tape) :
    input M z = Stations.seed 0 (UniversalCheckpoint.initialTape M z) := by
  rw [input,UniversalCheckpoint.compile_initial]
  rfl

#print axioms geometry
end Detector
