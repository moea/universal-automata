import FreeAlign

/-! One contiguous word, given by indexing a single reference row.
No operation enumerates the cells between widely separated samples. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

/-- Endpoints are inclusive. The word starts at the distinguishing
program bit, and ends at the last requested bit in the train. -/
def lo : Int := -4*reach+9
def hi : Int := 4*last+1

private def reference (j : Int) := Layout.leftWord bank.cycle (-bank.offset 98 + j)
private def picture := fly (Grid.row reference) gap (B 1250)
def word := ungroup picture

private theorem frontWord : reference 0 = subtractor 3 := by
  have h : (bank.batch 98)[0]? = some (subtractor 3) := by
    rw [←List.head?_eq_getElem?,header]
  have e := FreePhase.in_program (p:=98) (j:=0) (w:=subtractor 3) (by decide)
    (by rw [List.getElem?_append_left (bank.positive 98), h])
  simpa [reference] using e

private theorem firstSlot (i : Int) (l : 0 ≤ i) (r : i < gap) :
    picture i = Layout.atDigit (subtractor 3) i := by
  rw [picture,fly,if_neg (fun a => (Int.not_le.mpr r) a.1),Grid.row,
    show i/Grid.P = 0 by simp only [Grid.P,Layout.P,gap] at *; omega,
    show i%Grid.P = i by simp only [Grid.P,Layout.P,gap] at *; omega,frontWord]

private theorem vacant (i : Int) (l : 12 ≤ i) (r : i < gap) : picture i = 13 := by
  have len : (subtractor 3).length = 12 := by decide
  rw [firstSlot i (by omega) r, Layout.atDigit, List.getElem?_eq_none (by omega)]
  rfl

/-- A train agrees with a single copy from the start of its last copy
onward. This also covers the background past its end. -/
theorem last_copy (n i : Nat) : (B (n+1))[8*n+i]? = (B 1)[i]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : B (n+2) = hex "11d11ddd" ++ B (n+1) := by
      simp [B,List.replicate_succ,List.intercalate]
      rfl
    have len : (hex "11d11ddd").length = 8 := by decide
    rw [eq,List.getElem?_append_right (by omega),len,
        show 8*(n+1)+i-8=8*n+i by omega,ih]

private theorem train (n : Nat) {v : Nibble} (h : (B 1250)[n]? = some v) :
    picture (gap + n) = v := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [picture,fly,if_pos (by omega),show (gap + (n:Int)-gap).toNat = n by omega,h]
  rfl

private theorem program_bit : (picture (-reach+2)).getLsbD 2 = false := by
  obtain ⟨w,h,e⟩ := FreePhase.phase_test (p:=98) (by decide)
  have hw : reference (-106009) = w := by
    rw [reference,←Int.sub_eq_add_neg]
    have j := FreePhase.in_program (p:=98) (by decide) h
    rw [show ((106009:Nat):Int) = 106009 by rfl] at j
    exact j
  rw [picture,fly,if_neg (by unfold gap reach Layout.P; omega),Grid.row,
      show (-reach+2)/Grid.P = -106009 by decide, show (-reach+2)%Grid.P = 2 by decide,hw]
  exact e.mpr rfl

private theorem samples (x : BRow)
    (f : x 0 = 12) (s : x 1 = 7) (t : x 2 = 12)
    (c : x 4194304 = 13) (prev : x (gap-1) = 13) (a : x gap = 1)
    (pen : x (last-1) = 1) (z : x last = 1)
    (p : (x (-reach+2)).getLsbD 2 = false) : Match (ungroup x) 0 := by
  constructor
  · change [(x 0).getLsbD 0,(x 1).getLsbD 3,(x 1).getLsbD 2,(x 1).getLsbD 1,
        (x 1).getLsbD 0,(x 2).getLsbD 3] = _
    rw [f,s,t]; rfl
  · change [(x (gap-1)).getLsbD 2,(x (gap-1)).getLsbD 1,(x (gap-1)).getLsbD 0,
        (x gap).getLsbD 3,(x gap).getLsbD 2] = _
    rw [prev,a]; rfl
  · change [(x (last-1)).getLsbD 1,(x (last-1)).getLsbD 0,
        (x last).getLsbD 3,(x last).getLsbD 2] = _
    rw [pen,z]; rfl
  · change [(x 4194304).getLsbD 3,(x 4194304).getLsbD 2,(x 4194304).getLsbD 1] = _
    rw [c]; rfl
  · exact p

theorem word_match : Match word 0 := by
  refine samples picture ?_ ?_ ?_ (vacant _ (by decide) (by decide))
    (vacant _ (by decide) (by decide)) (train 0 (train_shape 1249).2.1)
    (train 9995 (last_copy 1249 3)) (train 9996 (train_shape 1249).2.2) program_bit
  all_goals rw [firstSlot _ (by decide) (by decide)]; rfl

/-- Seven bits for the shorter detector, in addition to the same marker.
The last two probes read the central 13 and the final 1 of the last copy. -/
theorem short_bits :
    word 0 = true ∧ word 12 = false ∧ word 43 = false ∧
    word (4*gap-4) = true ∧ word (4*gap) = false ∧
    word (4*gap+39984-7) = true ∧ word (4*gap+39984+1) = false := by
  change (picture 0).getLsbD 3 = true ∧ (picture 3).getLsbD 3 = false ∧
    (picture 10).getLsbD 0 = false ∧ (picture (gap-1)).getLsbD 3 = true ∧
    (picture (gap+↑(0:Nat))).getLsbD 3 = false ∧
    (picture (gap+↑(9994:Nat))).getLsbD 2 = true ∧
    (picture (gap+↑(9996:Nat))).getLsbD 2 = false
  rw [firstSlot 0 (by decide) (by decide), firstSlot 3 (by decide) (by decide),
      firstSlot 10 (by decide) (by decide), vacant _ (by decide) (by decide),
      train 0 (train_shape 1249).2.1, train 9994 (v:=13) (last_copy 1249 2),
      train 9996 (train_shape 1249).2.2]
  decide

theorem front_bits : (word 3,word 4,word 5,word 6) = (false,false,true,true) := by
  have h := word_match.front
  simp +arith [window] at h
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1]

/-- The support of the sparse observer, in ascending order. -/
def offsets : List Int :=
  [lo, 3,4,5,6,7,8, Layout.P,Layout.P+1,Layout.P+2,
   4*gap-3,4*gap-2,4*gap-1,4*gap,4*gap+1, 4*last-2,4*last-1,4*last,hi]

theorem support : offsets.length = 19 ∧ offsets.Nodup ∧
    ∀ i ∈ offsets, lo ≤ i ∧ i ≤ hi := by decide +kernel

private theorem transport {r : Row} {X : Int} (m : ∀ i ∈ offsets, r (X+i) = word i)
    (i : Int) (n : Nat) (used : ∀ j ∈ List.range n, i+j ∈ offsets) :
    window r (X+i) n = window word i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have here : i ∈ offsets := by simpa using used 0 (List.mem_range.mpr (by omega))
    rw [window,window,m i here,Int.add_assoc,ih]
    intro j hj
    rw [List.mem_range] at hj
    rw [show i+1+j = i+↑(j+1) by omega]
    exact used _ (List.mem_range.mpr (by omega))

theorem extract_sparse {r : Row} {X : Int} (m : ∀ i ∈ offsets, r (X+i) = word i) :
    Match r X := by
  have f := word_match
  constructor
  · rw [transport m _ _ (by decide)]; exact f.front
  · rw [show X+4*gap-3 = X+(4*gap-3) by omega,transport m _ _ (by decide)]
    exact f.lead
  · rw [show X+4*last-2 = X+(4*last-2) by omega,transport m _ _ (by decide)]
    exact f.tail
  · rw [transport m _ _ (by decide)]; exact f.clock
  · rw [show X-4*reach+9=X+lo by unfold lo; omega,m lo (by decide)]
    exact f.phase

theorem extract {r : Row} {X : Int} (m : ∀ i : Int, lo ≤ i → i ≤ hi → r (X+i) = word i) :
    Match r X :=
  extract_sparse fun i h => m i (support.2.2 i h).1 (support.2.2 i h).2

private theorem fixed {s : Int → Word} {L R : Int} (h : Intact s L R)
    (c : bank.cursor 98 L) (i : Int) (le : i < Layout.P) :
    Grid.row s (origin L + i) = Grid.row reference i := by
  rw [Grid.row,Grid.row,
    show (origin L+i)/Grid.P = L + i/Grid.P by simp only [origin,Grid.P,Layout.P]; omega,
    show (origin L+i)%Grid.P = i%Grid.P by simp only [origin,Grid.P,Layout.P]; omega,
    h.1 _ (by simp only [Grid.P, Layout.P] at *; omega),FreePhase.at_cursor c]
  rfl

private theorem fixed_flight {s : Int → Word} {L R : Int} (h : Intact s L R)
    (c : bank.cursor 98 L) (i : Int) (le : i < Layout.P) :
    fly (Grid.row s) (origin L+gap) (B 1250) (origin L+i) = picture i := by
  unfold picture fly
  rw [fixed h c _ le,show origin L+i-(origin L+gap) = i-gap by omega]
  split <;> rename_i e
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

/-- The leftmost reflected circuit block reads two more source bits.
The last flight fixes these as well as the one-bit right margin. -/
theorem displays_padded {u} (g : bank.Geometry u) (hit : ∃ i, signal (Bank.pop u i)) :
    ∃ t : Nat, ∃ X : Int, ∀ i : Int, lo-2 ≤ i → i ≤ hi+1 →
      ungroup (bank.orbit u t) (4*X+i) = word i := by
  obtain ⟨n,phase,one⟩ := hit
  obtain ⟨L,t,x,a,b,c,_,⟨R,s,rfl,_,intact⟩,high,low,travel⟩ := g.lastFlight n one
  rw [phase] at c
  let d := (a - (origin L+gap)).toNat
  have e : a - (d:Int) = origin L+gap := by
    simp only [d,gap,origin,Layout.P] at high ⊢; omega
  refine ⟨t+d,origin L,fun i _ upper => ?_⟩
  rw [travel d (by rw [e]; unfold gap; omega),e,word,ungroup,ungroup,
      show (4*origin L+i)/4 = origin L+i/4 by omega,
      show (4*origin L+i)%4 = i%4 by omega,
      fixed_flight intact c (i/4) (by simp only [hi,last,gap,Layout.P] at upper ⊢; omega)]

theorem displays {u} (g : bank.Geometry u) (hit : ∃ i, signal (Bank.pop u i)) :
    ∃ t : Nat, ∃ X : Int, ∀ i : Int, lo-1 ≤ i → i ≤ hi+1 →
      ungroup (bank.orbit u t) (4*X+i) = word i := by
  obtain ⟨t,X,h⟩ := displays_padded g hit
  exact ⟨t,X,fun i hl => h i (by omega)⟩

end Detector.Unrestricted
