import Amplitudes

/-! Relate the concrete station generator to the upstream cursor, and
identify every maximal flight between the read and the first subtraction. -/
namespace Detector
open Rule54Lean Manifest Encounters Checkpoint Route
open Program (bank)

theorem same_stations (d low : Nat) (xs : List Bool) :
    Program.stations d low xs = Stations.stations d low xs := by
  have debit (n : Nat) : Program.reductions n =
      (Stations.charges n).map subtractor := by
    unfold Program.reductions Stations.charges
    split <;> simp
  induction xs generalizing d low with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp only [Program.stations,Stations.stations,debit,ih] <;> rfl

theorem batches : bank.batch = batch := by
  funext p
  exact same_stations _ _ _

theorem same_cycle : bank.cycle = Stations.cycle := by
  unfold Bank.cycle Bank.leading
  rw [batches]
  rfl

theorem location (n : Nat) : bank.cursor (clock 0 n) (-(price 0 n:Int)) := by
  obtain ⟨k,e⟩ := cursor 0 n (by decide)
  rw [show offset 0=0 by rfl,Nat.zero_add] at e
  refine ⟨phase_lt _ _ (by decide), k, ?_⟩
  have off (p : Nat) : bank.offset p = (offset p:Int) := by
    unfold Bank.offset Bank.leading; rw [batches]; rfl
  rw [off,off,e,Int.natCast_add,Int.natCast_mul]
  rfl

private theorem firstSub (n : Nat) :
    Layout.leftWord Stations.cycle (-(price 0 n:Int)) = subtractor 3 := by
  have h := Program.header (clock 0 n)
  rw [batches] at h
  have pos := bank.positive (clock 0 n)
  rw [batches] at pos
  have e := bank_lookup n 0 pos
  rw [Int.natCast_zero,Int.sub_zero,←List.head?_eq_getElem?,h] at e
  exact e

/-- The current front is intact. Between it and the receiver bank
there are only vacant slots and records, which may be displaced. -/
def Intact (s : Sites) (L R : Int) : Prop :=
  s L = subtractor 3 ∧ ∀ j, L < j → j < R → s j = [] ∨ ∃ m, s j = markWord m

theorem Intact.read {s L R} (h : Intact s L R) : Bank.records (Grid.row s) L R := by
  have cell (j : Int) : Grid.row s (origin j) = Layout.atDigit (s j) 0 := by
    rw [Grid.row,show origin j / Grid.P = j by simp only [origin,Grid.P,Layout.P]; omega,
      show origin j % Grid.P = 0 by simp only [origin,Grid.P,Layout.P]; omega]
  constructor
  · rw [cell,h.1]; rfl
  intro j a b
  rw [cell]
  rcases h.2 j a b with e|⟨m,e⟩
  · rw [e]; left; rfl
  rw [e]
  unfold markWord
  cases m.bumped <;> first | left; rfl | right; rfl

theorem Intact.put {s L R i w} (h : Intact s L R) (hi : L < i)
    (hw : w = [] ∨ ∃ m, w = markWord m) : Intact (Grid.put s i w) L R := by
  refine ⟨by simp [Grid.put,Int.ne_of_gt hi,h.1],?_⟩
  intro j a b
  unfold Grid.put
  split
  · exact hw
  · exact h.2 j a b

theorem at_front (s : Strip) (n : Nat) (e : s.left = -(price 0 n:Int)) :
    Intact (stripSites s) s.left s.right := by
  constructor
  · rw [stripSites,if_pos (by omega),e,firstSub]
  intro j a b
  rw [stripSites,if_neg (by omega),if_neg (by omega)]
  induction s.data with
  | nil => exact .inl rfl
  | cons m ms ih =>
    rw [lookupMark]
    split
    · exact .inr ⟨m,rfl⟩
    · exact ih

private theorem pass_put {s L R} (g : Intact s L R) (m : Mark) (a : Nat) (w : Word)
    (h : L < m.slot) :
    let f := markAt m (passWest (width m.bit) a w)
    Intact (Grid.put s f.slot f.new) L R := by
  dsimp only
  apply g.put (by rw [marked_slot]; exact h)
  right
  refine ⟨m,?_⟩
  change WriterGrid.pad ((markAt m _).offset+0) _ = _
  rw [marked_offset]; rfl

private def amp (x : Bool) := Native.plusFlag 1242 8 x

private theorem canonical {u : List Bool} {n : Nat} {s : Sites} {i L R : Int} {x : Bool}
    (one : (Bank.pop u n).2.head? = some x)
    (cur : bank.cursor (Bank.pop u n).1 L) (intact : Intact s L R)
    (lb : L < i) (rb : i < R) (ms : List Mark)
    (ordered : ms.Pairwise (fun m k => m.slot > k.slot))
    (bounds : ∀ m ∈ ms, L < m.slot ∧ m.slot < i)
    {tail : List Located} (safe : Small tail) :
    Audit u n s i (ms.map (fun m => markAt m (passWest (width m.bit) (amp x) (B (amp x)))) ++
      locate L (subtractFixture 3 (amp x)) :: tail) x := by
  induction ms generalizing i s with
  | nil =>
    cases x
    · exact .step (.small (.inl (small_train (n:=1242) (by decide)))) safe.plan
    · apply Audit.step _ (safe.plan)
      exact .bus rfl one cur intact.read (by simp) (by rw [located_slot]; exact lb)
        rb (.inl (located_slot ..))
  | cons m ms ih =>
    obtain ⟨l,h⟩ := bounds m (.head _)
    have prev := (List.pairwise_cons.mp ordered).1
    let f := markAt m (passWest (width m.bit) (amp x) (B (amp x)))
    have rest := ih (pass_put intact m (amp x) (B (amp x)) l) l (by omega)
      ordered.tail (fun k hk => ⟨(bounds k (.tail _ hk)).1,prev k hk⟩)
    have slot : f.slot=m.slot := marked_slot ..
    rw [List.map_cons,List.cons_append]
    apply Audit.step (later:=x)
    · cases x
      · exact .small (.inl (small_train (n:=1242) (by decide)))
      · exact .bus rfl one cur intact.read (by rw [marked_slot];omega)
          (by rw [marked_slot];exact h) rb (.inr rfl)
    · rw [show f.slot=m.slot from slot] at rest ⊢
      exact rest

theorem classify {u : List Bool} {n : Nat} {s t : Strip} {es : List Located}
    (hv : s.valid) (e : s.left = -(price 0 n:Int))
    (queue : Bank.pop u n = (clock 0 n,letters s))
    (run : visit (clock 0 n) s = some (t,es)) :
    ∃ x, (Bank.pop u n).2.head? = some x ∧ Audit u n (stripSites s) (boundary s).slot es x := by
  obtain ⟨w,hw⟩ := Weighted.appendant_ends SourceMachine.codedRules
    (Weighted.phaseLetter (clock 0 n))
  have peq : program (clock 0 n) = w++[true] := hw
  have budget : Native.wordWeight w + 10 = 1233 := by
    have wt := Weighted.appendant_weight SourceMachine.codedRules (Weighted.phaseLetter (clock 0 n))
    rw [hw] at wt
    rw [Native.weight_formula]; simp [List.count_append] at wt; omega
  rw [visit,peq,List.dropLast_concat] at run
  match h : s.data with
  | [] => simp [pop,h] at run
  | [_] => simp [pop,h] at run
  | a::m::ms =>
    let s' := {s with data:=m::ms}
    cases he : execute s' 8 1242 (Native.plusFlag 1242 8 a.bit) w with
    | none => dsimp [s'] at he; simp [pop,h,he] at run
    | some z =>
      obtain ⟨out,v⟩ := z
      obtain ⟨tail,cut,safe⟩ := first_debit budget he
      have one : (Bank.pop u n).2.head? = some a.bit := by rw [queue,letters,h]; rfl
      have cur : bank.cursor (Bank.pop u n).1 s.left := by rw [queue,e]; exact location n
      have l := hv.2.1 a (by rw [h];simp)
      have r := hv.2.1 m (by rw [h];simp)
      have ord := hv.2.2
      rw [h] at ord
      have lt := (List.pairwise_cons.mp ord.tail).1
      have g := at_front s n e
      dsimp [s'] at he
      simp only [pop,h,List.isEmpty_cons,Bool.false_eq_true,if_false,he] at run
      cases run
      rw [cut,west,List.cons_append,List.cons_append]
      refine ⟨a.bit,one,?_⟩
      apply Audit.step (later:=a.bit)
      · exact .small (.inl (short_masks (n:=0) (d:=0) (by decide) (by decide)).1)
      have g' := g.put (i:=a.slot) (w:=[]) l.1 (.inl rfl)
      rw [marked_slot]
      apply Audit.step (later:=a.bit)
      · exact .small (.inl (short_masks (n:=amp a.bit) (d:=0)
        (by unfold amp; cases a.bit <;> decide) (by decide)).2.1)
      have g'' := pass_put g' m (amp a.bit) (R (amp a.bit)) r.1
      have res := canonical one cur g'' r.1 r.2 ms ord.tail.tail
        (fun k hk => ⟨(hv.2.1 k (by rw [h];simp [hk])).1,lt k hk⟩) safe
      rw [marked_slot] at res ⊢
      exact res
end Detector
