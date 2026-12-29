import Transit
import Program
import Rule54Lean.PhysicalSweep

/-! Annotate flights by the word reaching their destination. The flag says
whether a maximal train still has to cross the last gap during this pop. -/
namespace Detector
open Rule54 Rule54Lean Encounters Manifest WriterGrid Route
open Program (bank)

def light (w : Word) := w.length ≤ 9989 ∨ ∃ v, w = Manifest.east v ∧ (Manifest.east v).length ≤ 9942

/-- The two front slots at the checkpoint immediately before read n. -/
def ReadFront (u : List Bool) (n : Nat) (L R : Int) : Prop :=
  ∃ s past, schedule 0 (Encounters.start u) n = some (s,past) ∧ s.left = L ∧ s.right = R

/-- One uninterrupted flight on the actual strip of read n, with both
endpoints inside the indicated time interval. -/
def CrossingDuring (u : List Bool) (n start stop : Nat) : Prop :=
  ∃ (L R : Int) (t m : Nat) (x : BRow) (hi : Int),
    ReadFront u n L R ∧ bank.cursor (Bank.pop u n).1 L ∧
    Bank.preserved x L R ∧ Bank.records x L R ∧ quiet x 4096 ∧
    start ≤ t ∧ t+m ≤ stop ∧ origin (L+1) - 200000 ≤ hi ∧ hi < origin R ∧
    origin L ≤ hi-m ∧ hi-m ≤ origin L + 40005 ∧
    ∀ d : Nat, d ≤ m → bank.orbit u (t+d) = fly x (hi-d) (B 1250)

theorem CrossingDuring.weaken {u n a b c d} (h : CrossingDuring u n a b)
    (left : c ≤ a) (right : b ≤ d) : CrossingDuring u n c d := by
  obtain ⟨L,R,t,m,x,hi,front,cur,full,rec,bg,l,r,rest⟩ := h
  exact ⟨L,R,t,m,x,hi,front,cur,full,rec,bg,Nat.le_trans left l,Nat.le_trans r right,rest⟩

theorem CrossingDuring.crossing {u n a b} (h : CrossingDuring u n a b) :
    bank.crossing u (Bank.pop u n).1 := by
  obtain ⟨L,R,t,m,x,hi,_,cur,full,rec,_,_,_,lo,_,_,dest,along⟩ := h
  exact ⟨L,t,x,hi,hi-m,cur,rec.1,⟨R,full⟩,lo,dest,fun d hd => along d (by omega)⟩

inductive Leg (u : List Bool) (n : Nat) (s : Sites) (i : Int) (f : Located) :
    Bool → Bool → Prop where
  | small {flag} : light (incoming f) → Leg u n s i f flag flag
  | bus {L R : Int} {later : Bool} :
      incoming f = B 1250 → (Bank.pop u n).2.head? = some true →
      bank.cursor (Bank.pop u n).1 L → Bank.records (Grid.row s) L R → Intact s L R → ReadFront u n L R →
      L ≤ f.slot → f.slot < i → i < R → (f.slot = L ∨ later = true) →
      Leg u n s i f true later

inductive Audit (u : List Bool) (n : Nat) : Sites → Int → List Located → Bool → Prop where
  | nil {s i} : Audit u n s i [] false
  | step {s i f fs now later} : Leg u n s i f now later →
      Audit u n (Grid.put s f.slot f.new) f.slot fs later →
      Audit u n s i (f::fs) now

def Covered (u : List Bool) (t m : Nat) :=
  ∀ d < m, bank.View u (bank.orbit u (t+d))

theorem Covered.join {u t m k} (a : Covered u t m) (b : Covered u (t+m) k) :
    Covered u t (m+k) := by
  intro d hd
  by_cases h : d<m
  · exact a d h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m≤d)
  rw [←Nat.add_assoc]
  exact b r (by omega)

theorem history (u : List Bool) : History (bank.orbit u) := by
  intro t d
  unfold Bank.orbit
  rw [←Trajectory.grouped,←Trajectory.grouped,HashLife.evolve_add]

theorem Leg.check {u n s i f now later t m} (l : Leg u n s i f now later)
    (g : Grid.Parked s) (travel : Travel (bank.orbit u) s i f.slot (incoming f) t m) :
    Covered u t m ∧ (now=true → later=true ∨ CrossingDuring u n t (t+m)) := by
  have bg := idle_gap g
  cases l with
  | small h =>
    refine ⟨?_,fun e => Or.inl e⟩
    have safe (a : Int) : bank.View u (fly (Grid.row s) a (incoming f)) := by
      rcases h with len | ⟨v,eq,len⟩
      · exact .short bg len
      · rw [eq]; exact .eastward bg len
    intro d hd
    cases travel with
    | east _ along =>
      obtain ⟨a,eq⟩ := along d (by omega)
      rw [eq]; exact safe a
    | west _ a _ _ _ along => rw [along d (by omega)]; exact safe _
    | idle _ along =>
      rw [along d (by omega)]
      exact Bank.View.localStep (n:=0) (fun j x a b => bg j x (by omega) (by omega)) (by decide)
  | @bus L R later eq one cur rec full front left order right need =>
    rw [eq] at travel
    cases travel with
    | east h _ => omega
    | idle ne _ => exact (ne rfl).elim
    | west _ a lo hi dest along =>
      constructor
      · intro d hd
        rw [along d (by omega)]
        apply Bank.View.full bg
        refine ⟨n,L,R,one,cur,?_,?_,⟨s,rfl,g,full⟩,rec⟩ <;>
          simp only [origin,Layout.P] at hi dest ⊢ <;> omega
      · intro _
        rcases need with same|done
        · right
          refine ⟨L,R,t,m,Grid.row s,a,front,cur,⟨s,rfl,g,full⟩,rec,bg,Nat.le_refl _,Nat.le_refl _,
            ?_,?_,?_,?_,along⟩ <;>
            simp only [origin,Layout.P] at lo hi dest ⊢ <;> omega
        · exact Or.inl done

private theorem cut {a b : Word} {f : Located} {fs}
    (h : Chain a (f::fs) b) : a=incoming f ∧ Chain (outgoing f) fs b := by
  cases h with | cons _ k => exact ⟨rfl,k⟩

/-- Strengthening of Route.follow_clock for arbitrary times inside a pop.
Each induction step keeps both the flight and the collision interval. -/
theorem audit_route {u : List Bool} {n t : Nat} {flag : Bool}
    {s v : Sites} {e : Located} {es : List Located} {w : Word}
    (g : Grid.Parked s) (ready : Ready e) (prior : s e.slot=e.new)
    (ports : ∀ f∈es, Ready f) (valid : Claims.All Fixture.Valid es)
    (chain : Chain (outgoing e) es w) (grid : GridChain s es v) (clear : ClearPath s e es)
    (plan : Audit u n s e.slot es flag) (atStart : bank.orbit u t = departure s e) :
    Covered u t (elapsed e es) ∧ (flag=true → CrossingDuring u n t (t+elapsed e es)) ∧
    Grid.Parked v := by
  induction es generalizing e s t flag with
  | nil =>
    cases grid; cases plan
    exact ⟨(by intro d hd; cases hd), (by simp),g⟩
  | cons f fs ih =>
    cases plan with
    | @step _ _ _ _ _ later leg tailPlan =>
      cases grid with
      | cons _ old tail =>
        have rd := ports f (.head _)
        obtain ⟨o,p,a,b,ep,hp,mv⟩ := ready
        obtain ⟨v',r,c,d,fr,hr,mr⟩ := rd
        have pf := fields ep
        have rf := fields fr
        obtain ⟨word,next⟩ := cut chain
        have wave := pf.outgoing.symm.trans (word.trans rf.incoming)
        obtain ⟨⟨ord,inside⟩,rest⟩ := clear
        have dir := enter_direction r f.offset c d mr
        rw [rf.atIn,←dir] at ord
        have eq : coastTicks e f = flightTime c e.slot f.slot p r e.offset f.offset := by
          by_cases h : r.enterAt<0 <;> simp [coastTicks,flightTime,pf.atOut,rf.atIn,dir,h]
        have coast := coast_all (history u) (t:=t) g _ _ _ _ _ _ _ _ _ _
          mv mr hp.2.1 hr.2.1 o v' (prior.trans pf.new) (old.trans rf.old) wave ord inside
          (by simpa only [departure,pf.atOut,pf.outgoing] using atStart)
        rw [←eq,←rf.incoming] at coast
        obtain ⟨front,progress⟩ := leg.check g coast
        have arr : bank.orbit u (t+coastTicks e f) = arrival s f := by
          rw [history,atStart,eq]
          have h := (coast_clock s g _ _ _ _ _ _ _ _ _ _ mv mr hp.2.1 hr.2.1 o v'
             (prior.trans pf.new) (old.trans rf.old) wave ord inside).2
          simpa only [departure,arrival,pf.atOut,pf.outgoing,rf.atIn,rf.incoming] using h
        have nt : r.ticks=f.fixture.ticks := congrArg Fixture.ticks fr
        have insideView : Covered u (t+coastTicks e f) f.fixture.ticks := by
          intro j hj
          rw [history,arr,Trajectory.grouped]
          obtain ⟨dur,lo,hi,_⟩ := hr.2.1
          apply Bank.View.localStep _ (by omega)
          unfold arrival
          rw [rf.atIn,rf.incoming]
          apply quiet_at g f.slot <;> change _ ≤ _ <;>
            simp only [Grid.origin,Grid.P,origin] <;> omega
        let s' := Grid.put s f.slot f.new
        have g' : Grid.Parked s' := by
          unfold s'; rw [rf.new]
          exact Grid.update s g _ _ (hr.2.2 _ v').1 (hr.2.2 _ v').2
        have meet : bank.orbit u (t+(coastTicks e f+f.fixture.ticks)) = departure s' f := by
          rw [←Nat.add_assoc,history,arr]
          have h := realize s g f.slot f.offset v' r (old.trans rf.old) hr.1 hr.2.1
            (hr.2.2 _ v').1 (hr.2.2 _ v').2 (fr ▸ valid f (.head _))
          simpa only [←nt,s',arrival,departure,rf.atIn,rf.incoming,rf.atOut,rf.outgoing,rf.new] using h
        obtain ⟨back,ok,final⟩ := ih g' (ports f (.head _)) (by simp [s',Grid.put])
          (fun m h => ports m (.tail _ h)) (fun m h => valid m (.tail _ h))
          next tail rest tailPlan meet
        refine ⟨(front.join insideView).join back,?_,final⟩
        intro h
        rw [elapsed]
        rcases progress h with pending|done
        · exact (ok pending).weaken (by omega) (by omega)
        · exact done.weaken (by omega) (by omega)
end Detector
