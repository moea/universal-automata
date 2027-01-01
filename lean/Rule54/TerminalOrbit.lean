import TerminalReads
import Physical

/-! The whole orbit of an initial configuration. The word occurs once for
each read of a one at phase 98, provided that the appendant of this phase
is the only one with a one of debit 12. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest Encounters WriterGrid Route
open Rule54Lean.Track (solo overlay)
open Checkpoint (stripSites)
open Program (bank)

/-- The condition on the program. -/
def Marked : Prop := ∀ p < 396, marks 8 (program p).dropLast = if p = 98 then 1 else 0

private theorem active_known : Silent Manifest.active :=
  (transport.2.2.2.2.1).resolve_right fun h => absurd (congrArg Fixture.ticks h) (by
    rw [high_ticks]; decide)

/-- Before the first read command the word does not occur. -/
theorem opening (u : List Bool) (t : Nat) (ht : t < 8454129) {n : Nat} (hn : n < 4) {X : Int}
    (h : Begins (steps n (ungroup (bank.orbit u t))) X) : False := by
  let s := Grid.initialSites Stations.cycle u
  let i : Int := u.length+1
  let a := origin i-8388608
  have g : Grid.Parked s := Grid.actual_parked u
  have len : (E 2).length = 14 := by decide
  have atStart : bank.orbit u 0 = overlay (solo a (E 2)) (Grid.row s) := by
    rw [Bank.orbit,same_cycle,Grid.actual_overlay]; rfl
  have apart (d : Nat) (hd : d < 8388593) : Apart s (a+(d:Nat)) (E 2) := by
    intro k
    have sk := g.width k
    rcases (show k < i ∨ i ≤ k by omega) with c | c
    · right; left; simp only [a,origin,Layout.P] at *; omega
    · right; right; simp only [a,origin,Layout.P,len] at *; omega
  have blank (x : Int) (l : a-2 ≤ x) (r : x ≤ a+8388593+(E 2).length) : Grid.row s x = 13 := by
    have width := g.width (i-1)
    apply Grid.clearGap s g (i-1) x <;>
      simp only [a,origin,Grid.origin,Grid.P,Layout.P] at l r ⊢ <;> omega
  have rows (d : Nat) (hd : d ≤ 8388593) :
      bank.orbit u d = overlay (solo (a+(d:Nat)) (E 2)) (Grid.row s) := by
    have e := history u 0 d
    rw [Nat.zero_add] at e
    rw [e,atStart]
    exact Grid.east_coast s g a (E 2) d (Signals.eastMove (B 2)) fun x l r => blank x l (by omega)
  have flown (d : Nat) (hd : d ≤ 8388593) :
      bank.orbit u d = fly (Grid.row s) (a+(d:Nat)) (E 2) :=
    (rows d hd).trans (overlay_eq fun x l r => blank x (by omega) (by omega))
  by_cases early : t < 8388593
  · have step : tick (bank.orbit u t) = bank.orbit u (t+1) := by rw [history u t 1]; rfl
    rw [flown t (by omega),flown (t+1) (by omega),
      show a+((t+1:Nat):Int) = a+(t:Nat)+1 by omega] at step
    rw [flown t (by omega)] at h
    exact flight_east g (apart t early) hn step h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  obtain ⟨p,eq,support⟩ := active_has_port
  have same : p = activeP := port_injective eq
  subst p
  have meet : bank.orbit u 8388593 = start s i 0 activeP := by
    rw [rows _ (Nat.le_refl _),start]
    congr 2
    change a+((8388593:Nat):Int) = origin i+((0:Nat):Int)+(-15)
    simp only [a]; omega
  have old : s i = pad 0 activeP.before := by
    change (if i ≤ 0 then _ else if i ≤ _ then _ else Layout.receiver) = _
    rw [if_neg (by omega),if_neg (by omega)]; rfl
  rw [history,meet,Trajectory.grouped] at h
  have z := inside g old (by decide) support.1 support.2.1 (by omega) hn h
  exact active_known.1 (4*j+n) (by change _ < 4*65536; omega) _ z

theorem during (marked : Marked) (T : TransportValid) (W : WritersValid)
    (x : SourceMachine.State) (tape : SourceMachine.Tape) (n : Nat) :
    let u := Stations.seed x tape
    ∃ L : List (Nat × Int),
      (∀ t, readTime u n ≤ t → t < readTime u (n+1) → ∀ m < 4, ∀ X,
        Begins (steps m (ungroup (bank.orbit u t))) X → m = 0 ∧ (t-readTime u n,X) ∈ L) ∧
      (∀ h ∈ L, Occurs (ungroup (bank.orbit u (readTime u n+h.1))) h.2 ∧ ∃ j, h.2 = 4*j) ∧
      (signal (Bank.pop u n) → L.length = 1) ∧ (¬signal (Bank.pop u n) → L = []) := by
  let u := Stations.seed x tape
  obtain ⟨⟨s,past,reached,g,atTime⟩,_,_,_⟩ := prefix_all T W x tape n
  obtain ⟨s',past',run,hv,queue,left,_⟩ := from_input x tape n
  rw [reached] at run
  obtain ⟨rfl,rfl⟩ := Option.some.inj run
  have guard : 3 ≤ (letters s).count true := by
    have h := Weighted.ones_run SourceMachine.codedRules (0,u) n
    have base : 3 ≤ u.count true := Weighted.seed_ones _
    rw [queue] at h
    exact Nat.le_trans base h
  let p := clock 0 n
  obtain ⟨out,es,visitEq,_,_,_,cert⟩ := visit_once p s hv guard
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
  have ne : s.data ≠ [] := by intro e; simp [letters,e] at guard
  have blank := cleared buf hv ne
  have dep : bank.orbit u (readTime u n) = departure (stripSites s) (boundary s) := by
    rw [at_boundary]; exact atTime
  obtain ⟨a,tail,data⟩ := List.exists_cons_of_ne_nil ne
  have known : Claims.All Known es := by
    obtain ⟨w,wh⟩ := Weighted.appendant_ends SourceMachine.codedRules (Weighted.phaseLetter p)
    have peq : program p=w++[true] := wh
    have wg := Weighted.appendant_weight SourceMachine.codedRules (Weighted.phaseLetter p)
    rw [wh] at wg
    have budget : Native.wordWeight w+10=1233 := by
      rw [Native.weight_formula]; simp [List.count_append] at wg; omega
    have ht : tail ≠ [] := by
      intro h; cases hb : a.bit <;> simp [letters,data,h,hb] at guard
    obtain ⟨t,trace,hpop,_,htrace,_⟩ :=
      Claims.checked_pop transport writing s a tail w hv data ht budget
    rw [visit,peq,List.dropLast_concat,hpop] at visitEq
    cases visitEq
    exact htrace
  obtain ⟨none,some_⟩ := route (history u) g (ready_boundary s) blank ports (cert T W) known
    (w:=Y q) chain store clear dep
  have later : readTime u (n+1) = readTime u n + elapsed (boundary s) es := by
    rw [readTime,reached]
    simp [show visit (clock 0 n) s = some (out,es) from visitEq]
  have size := (hits_length (boundary s) es).trans
    ((visit_strikes p s out es a tail data visitEq).trans
      (by rw [marked p (phase_lt _ _ (by decide))]))
  have sig : signal (Bank.pop u n) ↔ a.bit = true ∧ p = 98 := by
    unfold signal
    rw [show Bank.pop u n = (clock 0 n,letters s) from queue]
    simp [letters,data,p,and_comm]
  refine ⟨hits (boundary s) es,fun t l r m hm X h => ?_,fun h hh => ⟨(some_ h hh).2,hits_four _ _ h hh⟩,?_,?_⟩
  · change readTime u n ≤ t at l
    change t < readTime u (n+1) at r
    rw [later] at r
    have := none (t-readTime u n) (by omega) m hm X
      (by rwa [show readTime u n+(t-readTime u n) = t by omega])
    exact this
  · intro h
    obtain ⟨bit,phase⟩ := sig.mp h
    rw [size,if_pos bit,if_pos phase]
  · intro h
    apply List.eq_nil_of_length_eq_zero
    rw [size]
    by_cases bit : a.bit = true
    · rw [if_pos bit,if_neg fun phase => h (sig.mpr ⟨bit,phase⟩)]
    · rw [if_neg bit]

private theorem elementary (u : List Bool) (t : Nat) :
    steps t (Layout.bit bank.cycle u) = steps (t%4) (ungroup (bank.orbit u (t/4))) := by
  rw [Bank.orbit,Layout.bit,← steps_ungroup,← steps_add]
  congr 1; omega

section
variable (marked : Marked) (T : TransportValid) (W : WritersValid)
  (x : SourceMachine.State) (tape : SourceMachine.Tape)
include marked T W

private theorem locate_read (t : Nat) (X : Int)
    (h : Begins (steps t (Layout.bit bank.cycle (Stations.seed x tape))) X) :
    ∃ n, readTime (Stations.seed x tape) n ≤ t/4 ∧ t/4 < readTime (Stations.seed x tape) (n+1) ∧
      signal (Bank.pop (Stations.seed x tape) n) := by
  let u := Stations.seed x tape
  rw [elementary] at h
  have late : readTime u 0 ≤ t/4 := by
    change 8454129 ≤ t/4
    by_cases e : t/4 < 8454129
    · exact (opening u _ e (by omega) h).elim
    · omega
  have grow (n : Nat) : n ≤ readTime u n := (prefix_all T W x tape n).2.1
  have ex : ∃ n, readTime u n ≤ t/4 ∧ t/4 < readTime u (n+1) := by
    have search (k : Nat) : t/4 < readTime u k → ∃ n, readTime u n ≤ t/4 ∧ t/4 < readTime u (n+1) := by
      induction k with
      | zero => intro l; omega
      | succ k ih =>
        intro l
        by_cases e : t/4 < readTime u k
        · exact ih e
        · exact ⟨k,by omega,l⟩
    exact search (t/4+1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grow _))
  obtain ⟨n,lo,hi⟩ := ex
  refine ⟨n,lo,hi,?_⟩
  obtain ⟨L,only,_,_,empty⟩ := during marked T W x tape n
  apply Classical.byContradiction
  intro no
  have := (only _ lo hi _ (by omega) X h).2
  rw [empty no] at this
  cases this

/-- The first 285 cells already decide whether a one is read at phase 98. -/
theorem sound (h : ∃ t X, Begins (steps t (Layout.bit bank.cycle (Stations.seed x tape))) X) :
    ∃ n, signal (Bank.pop (Stations.seed x tape) n) := by
  obtain ⟨t,X,h⟩ := h
  obtain ⟨n,_,_,s⟩ := locate_read marked T W x tape t X h
  exact ⟨n,s⟩

theorem complete (h : ∃ n, signal (Bank.pop (Stations.seed x tape) n)) :
    ∃ t X, Occurs (steps (4*t) (Layout.bit bank.cycle (Stations.seed x tape))) (4*X) := by
  obtain ⟨n,s⟩ := h
  obtain ⟨L,_,here,size,_⟩ := during marked T W x tape n
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (size s)
  obtain ⟨occurs,j,hj⟩ := here b (by rw [hb]; exact List.mem_singleton_self _)
  refine ⟨readTime (Stations.seed x tape) n+b.1,j,?_⟩
  rw [Layout.bit,steps_ungroup,← hj]
  exact occurs

theorem unique (one : ∀ i j, signal (Bank.pop (Stations.seed x tape) i) →
      signal (Bank.pop (Stations.seed x tape) j) → i = j) {t t' : Nat} {X X' : Int}
    (h : Begins (steps t (Layout.bit bank.cycle (Stations.seed x tape))) X)
    (h' : Begins (steps t' (Layout.bit bank.cycle (Stations.seed x tape))) X') :
    t = t' ∧ X = X' := by
  obtain ⟨n,lo,hi,s⟩ := locate_read marked T W x tape t X h
  obtain ⟨n',lo',hi',s'⟩ := locate_read marked T W x tape t' X' h'
  obtain rfl := one n n' s s'
  obtain ⟨L,only,_,size,_⟩ := during marked T W x tape n
  rw [elementary] at h h'
  obtain ⟨z,a⟩ := only _ lo hi _ (by omega) X h
  obtain ⟨z',a'⟩ := only _ lo' hi' _ (by omega) X' h'
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (size s)
  rw [hb,List.mem_singleton] at a a'
  have e := a.trans a'.symm
  simp only [Prod.mk.injEq] at e
  exact ⟨by omega,e.2⟩
end
end Detector.Terminal
