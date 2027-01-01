import TerminalCollisions
import Transit
import Rule54Lean.RouteClock

/-! Follow a list of collisions through its flights. The word occurs once
for each exceptional collision in the list, and nowhere else. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest Encounters WriterGrid Route
open Rule54Lean.Track (solo overlay)

section
variable {s : Int → Word} {Y : Nat → BRow} {t : Nat}

private theorem apart_blank (g : Grid.Parked s) {a : Int} {w : Word} (h : Apart s a w) (x : Int)
    (l : a-2 ≤ x) (u : x ≤ a+w.length+1) : Grid.row s x = 13 := by
  let k := x/Layout.P
  rw [Grid.near_site s g k x (by simp only [k,Grid.origin,Grid.P,Layout.P]; omega)
    (by simp only [k,Grid.origin,Grid.P,Layout.P]; omega)]
  apply Classical.byContradiction
  intro ne
  have b := Track.solo_nonether _ _ _ ne
  change origin k ≤ x ∧ x < origin k+_ at b
  rcases h k with e | e | e
  · rw [e] at b; simp at b; omega
  · omega
  · omega

private theorem west_run (hist : History Y) (g : Grid.Parked s) {a : Int} {w : Word}
    (move : WillFly false w) (n : Nat) (h : ∀ d < n, Apart s (a-(d:Nat)) w)
    (start : Y t = overlay (solo a w) (Grid.row s)) :
    ∀ d ≤ n, Y (t+d) = overlay (solo (a-(d:Nat)) w) (Grid.row s) := by
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero,start]; congr 2; omega
  | succ d ih =>
    intro le
    rw [← Nat.add_assoc,hist (t+d) 1,ih (by omega),
      Grid.west_coast s g _ w 1 move (fun x l u => apart_blank g (h d (by omega)) x (by omega) u)]
    congr 2; omega

private theorem east_run (hist : History Y) (g : Grid.Parked s) {a : Int} {w : Word}
    (move : WillFly true w) (n : Nat) (h : ∀ d < n, Apart s (a+(d:Nat)) w)
    (start : Y t = overlay (solo a w) (Grid.row s)) :
    ∀ d ≤ n, Y (t+d) = overlay (solo (a+(d:Nat)) w) (Grid.row s) := by
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero,start]; congr 2; omega
  | succ d ih =>
    intro le
    rw [← Nat.add_assoc,hist (t+d) 1,ih (by omega),
      Grid.east_coast s g _ w 1 move (fun x l u => apart_blank g (h d (by omega)) x l (by omega))]
    congr 2; omega

private theorem flown (g : Grid.Parked s) {a b : Int} {w : Word} (h : Apart s a w)
    (near : b = a ∨ b = a-1 ∨ b = a+1) :
    overlay (solo b w) (Grid.row s) = fly (Grid.row s) b w :=
  overlay_eq fun x l u => apart_blank g h x (by omega) (by omega)

/-- No row of a flight shows the word. -/
theorem coast_none (hist : History Y) (g : Grid.Parked s)
    (i j : Int) (p r : Port) (o v : Nat) (before outDir inDir after : Bool)
    (hp : Flight p o before outDir) (hr : Flight r v inDir after)
    (pr : p.room) (rr : r.room) (ho : o ≤ 5) (hv : v ≤ 5)
    (depart : s i = ParkedPart.stored o p.parked) (arrive : s j = pad v r.before)
    (wave : p.exitWave = r.enter) (order : forward inDir i j)
    (inner : ∀ k, min i j < k → k < max i j → s k = [])
    (calm : Approach r ∨ (r.before.length:Int)+4 < r.enterAt)
    (start : Y t = overlay (solo (origin i+o+p.exitAt) p.exitWave) (Grid.row s))
    (d : Nat) (hd : d < flightTime inDir i j p r o v) {n : Nat} (hn : n < 4) {X : Int}
    (h : Begins (steps n (ungroup (Y (t+d)))) X) : False := by
  have src := (flight_ranges p o pr ho).2
  have dst := (flight_ranges r v rr hv).1
  have input := hr.enterClear
  have output := hp.exitClear
  have motion := hp.outgoing
  have size := g.width
  have pl : ((pad v r.before).length:Int) = v+r.before.length := by
    simp only [pad,List.length_append,List.length_replicate]; omega
  rw [← wave] at dst
  have tick_next (d : Nat) : tick (Y (t+d)) = Y (t+(d+1)) := by
    rw [← Nat.add_assoc,hist (t+d) 1]; rfl
  by_cases same : outDir = inDir
  · subst outDir
    let a := origin i+o+p.exitAt
    let b := origin j+v+r.enterAt
    have da : a = origin i+o+p.exitAt := rfl
    have db : b = origin j+v+r.enterAt := rfl
    change Y t = overlay (solo a _) _ at start
    cases inDir with
    | false =>
      change j < i at order
      have dist : a-((flightTime false i j p r o v : Nat):Int) = b := by
        simp only [a,b,flightTime,Grid.westTime,Bool.false_eq_true,ite_false,
          Grid.origin,Grid.P,origin,Layout.P] at *
        omega
      change ((pad v r.before).length:Int) ≤ (v:Int)+r.enterAt-1 at input
      change ParkedPart.stored o p.parked = [] ∨ (o:Int)+p.exitAt+(p.exitWave.length:Int)+1<0 at output
      have clear (d : Nat) (hd : d < flightTime false i j p r o v) :
          Apart s (a-(d:Nat)) p.exitWave := by
        intro k
        have sk := size k
        rcases Int.lt_trichotomy k j with c | rfl | c
        · right; left; simp only [origin,Layout.P] at *; omega
        · right; left; rw [arrive]; omega
        rcases Int.lt_trichotomy k i with c' | rfl | c'
        · left; exact inner k (by omega) (by omega)
        · rcases output with e | e
          · left; rw [depart,e]
          · right; right; omega
        · right; right; simp only [origin,Layout.P] at *; omega
      have rows := west_run hist g motion _ clear start
      have now := clear d hd
      have e0 := (rows d (by omega)).trans (flown g now (.inl rfl))
      have e1 := (rows (d+1) (by omega)).trans (flown g now (.inr (.inl (by omega))))
      have step := tick_next d
      rw [e0,e1,show a-((d+1:Nat):Int) = a-(d:Nat)-1 by omega] at step
      rw [e0] at h
      obtain ⟨k,ne,left,bounds,near⟩ := flight_west g now hn step h
      have sk := size k
      have low := bounds _ (Int.le_refl _) left
      have high := bounds _ left (Int.le_refl _)
      have kj : k = j := by
        rcases Int.lt_trichotomy k j with c | c | c
        · simp only [origin,Layout.P] at *; omega
        · exact c
        rcases Int.lt_trichotomy k i with c' | rfl | c'
        · exact (ne (inner k (by omega) (by omega))).elim
        · rcases output with e | e
          · exact (ne (depart.trans e)).elim
          · omega
        · simp only [origin,Layout.P] at *; omega
      subst k
      have sl : ((s j).length:Int) = v+r.before.length := by rw [arrive]; exact pl
      rw [sl] at low left
      have calm' : Clear r.before ∨ (r.before.length:Int)+4 < r.enterAt := by
        rcases calm with c | c
        · exact c (by omega)
        · exact .inr c
      rcases calm' with c | c
      · refine c n hn (X-4*(origin j+v)) (by omega) fun e he => ?_
        have small : ∀ e ∈ Interior.probes, e.1 < 128 := by decide
        have := small e he
        rw [← h.core e he]
        apply Interior.steps_shift
        intro z zl zu
        unfold ungroup
        rw [fly,if_neg (by omega),near _ (by omega) (by omega),arrive,solo_pad]
        congr 1
        · unfold solo
          rw [Signals.single,Signals.single]
          congr 1; omega
        · omega
      · omega
    | true =>
      change i < j at order
      have dist : a+((flightTime true i j p r o v : Nat):Int) = b := by
        simp only [a,b,flightTime,Grid.eastTime,ite_true,Grid.origin,Grid.P,origin,Layout.P] at *
        omega
      change (v:Int)+r.enterAt+(r.enter.length:Int)<0 at input
      rw [← wave] at input
      change ParkedPart.stored o p.parked = [] ∨
        ((ParkedPart.stored o p.parked).length:Int) ≤ (o:Int)+p.exitAt-2 at output
      have clear (d : Nat) (hd : d < flightTime true i j p r o v) :
          Apart s (a+(d:Nat)) p.exitWave := by
        intro k
        have sk := size k
        rcases Int.lt_trichotomy k i with c | rfl | c
        · right; left; simp only [origin,Layout.P] at *; omega
        · rcases output with e | e
          · left; rw [depart,e]
          · right; left; rw [depart]; omega
        rcases Int.lt_trichotomy k j with c' | rfl | c'
        · left; exact inner k (by omega) (by omega)
        · right; right; omega
        · right; right; simp only [origin,Layout.P] at *; omega
      have rows := east_run hist g motion _ clear start
      have now := clear d hd
      have e0 := (rows d (by omega)).trans (flown g now (.inl rfl))
      have e1 := (rows (d+1) (by omega)).trans (flown g now (.inr (.inr (by omega))))
      have step := tick_next d
      rw [e0,e1,show a+((d+1:Nat):Int) = a+(d:Nat)+1 by omega] at step
      rw [e0] at h
      exact flight_east g now hn step h
  · have motion' := hr.incoming
    rw [← wave] at motion'
    have idle : ∀ z, solo z p.exitWave = fun _ => 13 := by
      cases outDir <;> cases inDir <;> first
        | contradiction
        | exact two_directions_ether _ motion motion'
        | exact two_directions_ether _ motion' motion
    have e : Y t = Grid.row s := by rw [start,idle]; funext x; simp [overlay]
    rw [hist t d,e,Splicing.fixed_evolve H (Grid.row s) (Grid.idle s g)] at h
    exact idle_none g hn h
end

open Classical in
/-- Ticks and cells at which the word occurs, counted from the departure
that precedes the list. -/
noncomputable def hits (e : Located) : List Located → List (Nat × Int)
  | [] => []
  | f::fs => (if f.fixture = high then [(coastTicks e f+313,4*f.atPos)] else []) ++
      (hits f fs).map fun h => (coastTicks e f+f.fixture.ticks+h.1,h.2)

open Classical in
theorem hits_length (e : Located) (es : List Located) :
    (hits e es).length = es.countP fun f => decide (f.fixture = high) := by
  induction es generalizing e with
  | nil => rfl
  | cons f fs ih =>
    rw [hits,List.length_append,List.length_map,ih,List.countP_cons]
    by_cases h : f.fixture = high <;> simp [h] <;> omega

theorem hits_four (e : Located) (es : List Located) : ∀ h ∈ hits e es, ∃ j, h.2 = 4*j := by
  induction es generalizing e with
  | nil => intro h hh; cases hh
  | cons f fs ih =>
    intro h hh
    rcases List.mem_append.mp hh with m | m
    · split at m
      · rw [List.mem_singleton] at m; exact ⟨f.atPos,by rw [m]⟩
      · cases m
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
      exact ih f k hk

private theorem cut {a b : Word} {f : Located} {fs}
    (h : Chain a (f::fs) b) : a = incoming f ∧ Chain (outgoing f) fs b := by
  cases h with | cons _ k => exact ⟨rfl,k⟩

theorem atPos_eq (f : Located) : origin f.slot+(f.offset:Int) = f.atPos := by
  simp only [Located.slot,Located.offset,origin,P,Layout.P]; omega

/-- The induction of upstream's follow_clock, for the rows in between. -/
theorem route {Y : Nat → BRow} (hist : History Y) {t : Nat}
    {s v : Sites} {e : Located} {es : List Located} {w : Word}
    (g : Grid.Parked s) (ready : Ready e) (prior : s e.slot = e.new)
    (ports : ∀ f ∈ es, Ready f) (valid : Claims.All Fixture.Valid es) (known : Claims.All Known es)
    (chain : Chain (outgoing e) es w) (grid : GridChain s es v) (clear : ClearPath s e es)
    (atStart : Y t = departure s e) :
    (∀ d < elapsed e es, ∀ n < 4, ∀ X, Begins (steps n (ungroup (Y (t+d)))) X →
      n = 0 ∧ (d,X) ∈ hits e es) ∧
    (∀ h ∈ hits e es, h.1 < elapsed e es ∧ Occurs (ungroup (Y (t+h.1))) h.2) := by
  induction es generalizing e s t with
  | nil => exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _),fun h hh => by cases hh⟩
  | cons f fs ih =>
    cases grid with
    | cons _ old tail =>
      have rd := ports f (.head _)
      obtain ⟨o,p,a,b,ep,hp,mv⟩ := ready
      obtain ⟨v',r,c,d',fr,hr,mr⟩ := rd
      have pf := fields ep
      have rf := fields fr
      obtain ⟨word,next⟩ := cut chain
      have wave := pf.outgoing.symm.trans (word.trans rf.incoming)
      obtain ⟨⟨ord,inside_⟩,rest⟩ := clear
      have dir := enter_direction r f.offset c d' mr
      rw [rf.atIn,←dir] at ord
      have eq : coastTicks e f = flightTime c e.slot f.slot p r e.offset f.offset := by
        by_cases h : r.enterAt<0 <;> simp [coastTicks,flightTime,pf.atOut,rf.atIn,dir,h]
      have start' : Y t = overlay (solo (origin e.slot+(e.offset:Int)+p.exitAt) p.exitWave)
          (Grid.row s) := by
        simpa only [departure,pf.atOut,pf.outgoing] using atStart
      have calm : Approach r ∨ (r.before.length:Int)+4 < r.enterAt := by
        rcases known f (.head _) with q | q
        · exact .inl (q.2 r fr hr.1)
        · exact .inr (high_wide r (fr.trans q))
      have coast := coast_none hist g _ _ _ _ _ _ _ _ _ _
        mv mr hp.2.1 hr.2.1 o v' (prior.trans pf.new) (old.trans rf.old) wave ord inside_ calm start'
      rw [←eq] at coast
      have arr : Y (t+coastTicks e f) = start s f.slot f.offset r := by
        rw [hist,atStart,eq]
        have h := (coast_clock s g _ _ _ _ _ _ _ _ _ _ mv mr hp.2.1 hr.2.1 o v'
           (prior.trans pf.new) (old.trans rf.old) wave ord inside_).2
        simpa only [departure,start,pf.atOut,pf.outgoing] using h
      have nt : r.ticks=f.fixture.ticks := congrArg Fixture.ticks fr
      have short := hr.2.1.1
      have row (j : Nat) : Y (t+coastTicks e f+j) = ticks j (start s f.slot f.offset r) := by
        rw [hist,arr,Trajectory.grouped]
      let s' := Grid.put s f.slot f.new
      have g' : Grid.Parked s' := by
        unfold s'; rw [rf.new]
        exact Grid.update s g _ _ (hr.2.2 _ v').1 (hr.2.2 _ v').2
      have meet : Y (t+(coastTicks e f+f.fixture.ticks)) = departure s' f := by
        rw [←Nat.add_assoc,hist,arr]
        have h := realize s g f.slot f.offset v' r (old.trans rf.old) hr.1 hr.2.1
          (hr.2.2 _ v').1 (hr.2.2 _ v').2 (fr ▸ valid f (.head _))
        simpa only [←nt,s',start,departure,rf.atOut,rf.outgoing,rf.new] using h
      obtain ⟨none,some⟩ := ih g' (ports f (.head _)) (by simp [s',Grid.put])
        (fun m h => ports m (.tail _ h)) (fun m h => valid m (.tail _ h))
        (fun m h => known m (.tail _ h)) next tail rest meet
      constructor
      · intro d hd n hn X h
        rw [elapsed] at hd
        rw [hits]
        by_cases fly : d < coastTicks e f
        · exact (coast d fly hn h).elim
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt fly)
        by_cases meeting : j < f.fixture.ticks
        · rw [←Nat.add_assoc,row] at h
          have z := inside g (old.trans rf.old) v' hr.1 hr.2.1 (by omega) hn h
          rw [fr,atPos_eq] at z
          rcases known f (.head _) with q | q
          · exact (q.1 (4*j+n) (by omega) _ z).elim
          · rw [q] at z meeting
            obtain ⟨time,place⟩ := high_once (by omega) z
            refine ⟨by omega,List.mem_append_left _ ?_⟩
            rw [if_pos q,List.mem_singleton]
            exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt meeting)
          have h' := none m (by omega) n hn X (by
            rwa [show t+(coastTicks e f+(f.fixture.ticks+m)) =
              t+(coastTicks e f+f.fixture.ticks)+m by omega] at h)
          refine ⟨h'.1,List.mem_append_right _ (List.mem_map.mpr ⟨_,h'.2,?_⟩)⟩
          exact Prod.ext (by dsimp only; omega) rfl
      · intro h hh
        rw [hits] at hh
        rw [elapsed]
        rcases List.mem_append.mp hh with m | m
        · by_cases q : f.fixture = high
          · rw [if_pos q,List.mem_singleton] at m
            subst h
            have ht : f.fixture.ticks = 2048 := by rw [q,high_ticks]
            refine ⟨by dsimp only; omega,fun i => ?_⟩
            dsimp only
            rw [← Nat.add_assoc,row]
            have hi := i.isLt
            have z := inside_cells g (old.trans rf.old) hr.1 (m:=313) (n:=0) (by decide)
              (by decide) (4*f.atPos+i.val) (by rw [← atPos_eq]; omega) (by rw [← atPos_eq]; omega)
            rw [fr,q,atPos_eq,show 4*f.atPos+(i.val:Int)-4*f.atPos = 0+i.val by omega] at z
            exact z.trans (high_occurs i)
          · rw [if_neg q] at m; cases m
        · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
          obtain ⟨l,x⟩ := some k hk
          refine ⟨by dsimp only; omega,?_⟩
          dsimp only
          rwa [show t+(coastTicks e f+f.fixture.ticks+k.1) =
            t+(coastTicks e f+f.fixture.ticks)+k.1 by omega]

end Detector.Terminal
