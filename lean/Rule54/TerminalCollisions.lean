import TerminalCode
import TerminalMeeting
import InteriorRuns
import Rule54Lean.TransportPorts
import Rule54Lean.ClaimChecks

/-! Every collision of the layout, except one, runs without the word. In
the exceptional one, the terminal for one with parameter 18 receives a
train of sixteen particles, and the word occurs once, after 1252 steps. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest WriterGrid
open Rule54Lean.Track (solo overlay)
open Interior (Absent Run Codes)

/-- Background on both sides, the station, a gap and the incoming word. -/
def stage (m k n : Nat) (u v : Word) : Word :=
  List.replicate m 13 ++ (u ++ (List.replicate k 13 ++ (v ++ List.replicate n 13)))

private theorem value_append (u v : Word) (j : Int) (hj : 0 ≤ j) :
    Signals.value (u++v) j = if j < u.length then Signals.value u j else Signals.value v (j-u.length) := by
  by_cases h : j < u.length
  · rw [if_pos h,Signals.value,Signals.value,if_neg (by omega),if_neg (by omega),
      List.getElem?_append_left (by omega)]
  · rw [if_neg h,Signals.value,Signals.value,if_neg (by omega),if_neg (by omega),
      List.getElem?_append_right (by omega)]
    congr 2; omega

private theorem value_blank (n : Nat) (j : Int) : Signals.value (List.replicate n 13) j = 13 := by
  unfold Signals.value
  split
  · rfl
  · rw [List.getElem?_replicate]; split <;> rfl

private theorem value_out (w : Word) (j : Int) (h : j < 0 ∨ (w.length:Int) ≤ j) :
    Signals.value w j = 13 := by
  by_cases c : j < 0
  · rw [Signals.value,if_pos c]
  · rw [Signals.value,if_neg c,List.getElem?_eq_none (by omega)]; rfl

private theorem stage_value (m k n : Nat) (u v : Word) (d : Int) :
    Signals.value (stage m k n u v) (d+m) =
      if d < (u.length:Int) then Signals.value u d else Signals.value v (d-(u.length+k)) := by
  by_cases h : d < -(m:Int)
  · rw [value_out _ _ (.inl (by omega)),if_pos (by omega),value_out _ _ (.inl (by omega))]
  rw [stage,value_append _ _ _ (by omega),List.length_replicate,value_blank,
    show d+(m:Int)-m = d by omega]
  by_cases h1 : d < 0
  · rw [if_pos (by omega),if_pos (by omega),value_out _ _ (.inl h1)]
  rw [if_neg (by omega),value_append _ _ _ (by omega)]
  by_cases h2 : d < u.length
  · rw [if_pos h2,if_pos h2]
  rw [if_neg h2,if_neg h2,value_append _ _ _ (by omega),List.length_replicate,value_blank,
    show d-(u.length:Int)-k = d-(u.length+k) by omega]
  by_cases h3 : d < u.length+k
  · rw [if_pos (by omega),value_out _ _ (.inl (by omega))]
  rw [if_neg (by omega),value_append _ _ _ (by omega),value_blank]
  by_cases h4 : d-(u.length+k) < v.length
  · rw [if_pos h4]
  · rw [if_neg h4,value_out _ _ (.inr (by omega))]

theorem stage_paint (m k n : Nat) (u v : Word) :
    paint [(0,u),((u.length:Int)+k,v)] = solo (-(m:Int)) (stage m k n u v) := by
  rw [Track.two_solos _ _ _ _ (.inl (by omega))]
  funext d
  unfold overlay solo
  simp only [Signals.single]
  rw [show d- -(m:Int) = d+m by omega,stage_value,Int.sub_zero]
  by_cases h : d < u.length
  · rw [if_pos h,value_out v _ (.inl (by omega)),if_pos rfl]
  · rw [if_neg h,value_out u _ (.inr (by omega))]
    split
    · rename_i e; exact e.symm
    · rfl

/-- A window so wide that its margins stay background. -/
theorem margins {x : BRow} {A B : Int} (out : ∀ d, d < A ∨ B ≤ d → x d = 13) {t : Nat} {X : Int}
    (b : Interior.Core (steps t (ungroup x)) X) : 4*A-t ≤ X+300 ∧ X ≤ 4*B+t := by
  constructor
  · by_cases c : 4*A-t ≤ X+300
    · exact c
    · exact (Interior.background (fun d _ u => out d (.inl (by omega))) b).elim
  · by_cases c : X ≤ 4*B+t
    · exact c
    · exact (Interior.background (fun d l _ => out d (.inr (by omega))) b).elim

/-! The terminal for one with parameter 18. -/

/-- The collision at a read of zero, and the one at a read of one. -/
def low : Fixture := (writer 12 6 true)[0]?.getD ⟨0,[],[]⟩
def high : Fixture := (writer 12 6 true)[1]?.getD ⟨0,[],[]⟩

theorem power : ceilPow 1408 = 2048 := by
  have a := (Nat.log2_lt (show 1407 ≠ 0 by decide) (k:=11)).mpr (by decide)
  have b := (Nat.le_log2 (show 1407 ≠ 0 by decide) (k:=10)).mpr (by decide)
  have e : (1408-1).log2+1 = 11 := by change Nat.log2 1407+1 = 11; omega
  unfold ceilPow
  rw [e]

private theorem shape : low.ticks = 2048 ∧ high.ticks = 2048 ∧
    low.before = [(0,term true 18),(((term true 18).length:Int)+315,B 4)] ∧
    high.before = [(0,term true 18),(((term true 18).length:Int)+315,B 16)] := by
  refine ⟨power,power,?_,?_⟩
  · change [(0,term true 18),(352,B 4)] = _
    rw [show ((term true 18).length:Int)+315 = 352 by decide]
  · change [(0,term true 18),(352,B 16)] = _
    rw [show ((term true 18).length:Int)+315 = 352 by decide]

def lowRow : Nat := code 0 (stage 4200 315 4319 (term true 18) (B 4))
def highRow : Nat := code 0 (stage 4200 315 4223 (term true 18) (B 16))

private theorem widths : (stage 4200 315 4319 (term true 18) (B 4)).length = 8900 ∧
    (stage 4200 315 4223 (term true 18) (B 16)).length = 8900 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem lowNever : never 8192 lowRow (2^35316-1) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem highNever : never 1252 highRow (2^35316-1) = true ∧
    places (state 1252 highRow) (2^32812-1) nine = 2^17263 ∧
    never 6939 (state 1253 highRow) (2^32810-1) = true := by decide +kernel

set_option exponentiation.threshold 400 in
set_option maxRecDepth 100000 in
private theorem highWord :
    Nat.mod (Nat.shiftRight (state 1252 highRow) 17244) (2^304) = code 0 word := by
  decide +kernel

private theorem outside (u v : Word) (k : Nat) (d : Int)
    (h : d < 0 ∨ (u.length:Int)+k+v.length ≤ d) : paint [(0,u),((u.length:Int)+k,v)] d = 13 := by
  rw [Track.two_solos _ _ _ _ (.inl (by omega)),overlay]
  have e (a : Int) (w : Word) (o : d < a ∨ a+w.length ≤ d) : solo a w d = 13 := by
    apply Classical.byContradiction
    intro ne
    have := Track.solo_nonether _ _ _ ne
    omega
  rw [if_pos (e _ _ (by omega)),e _ _ (by omega)]

private theorem stage_codes (m k n : Nat) (u v : Word) :
    Codes (code 0 (stage m k n u v)) (4*(stage m k n u v).length)
      (ungroup (paint [(0,u),((u.length:Int)+k,v)])) (-(4*(m:Int))) := by
  have c := codes (stage m k n u v) (-(m:Int))
  rwa [← stage_paint,Int.mul_neg] at c

private theorem lowFacts : Codes lowRow (35316+284) (ungroup (paint low.before)) (-16800) ∧
    ∀ d : Int, d < 0 ∨ 480 ≤ d → paint low.before d = 13 := by
  have c := stage_codes 4200 315 4319 (term true 18) (B 4)
  rw [widths.1] at c
  have l : (term true 18).length = 37 := by decide
  have b := blen 4
  constructor
  · rw [shape.2.2.1]; exact c
  · rw [shape.2.2.1]; exact fun d h => outside _ _ 315 d (by omega)

private theorem highFacts : Codes highRow (35316+284) (ungroup (paint high.before)) (-16800) ∧
    ∀ d : Int, d < 0 ∨ 480 ≤ d → paint high.before d = 13 := by
  have c := stage_codes 4200 315 4223 (term true 18) (B 16)
  rw [widths.2] at c
  have l : (term true 18).length = 37 := by decide
  have b := blen 16
  constructor
  · rw [shape.2.2.2]; exact c
  · rw [shape.2.2.2]; exact fun d h => outside _ _ 315 d (by omega)

theorem low_none : NoWord low := by
  intro t ht X b
  rw [shape.1] at ht
  have m := margins (A:=0) (B:=480) lowFacts.2 b.core
  exact never_sound 8192 35316 _ _ _ (by decide) lowFacts.1
    lowNever t (by omega) X (by omega) (by omega) b

/-- The word occurs once. -/
theorem high_once {t : Nat} (ht : t < 4*high.ticks) {X : Int}
    (b : Begins (steps t (ungroup (paint high.before))) X) : t = 1252 ∧ X = 0 := by
  rw [shape.2.1] at ht
  have m := margins (A:=0) (B:=480) highFacts.2 b.core
  have c := highFacts.1
  obtain ⟨first,now,rest⟩ := highNever
  rcases Nat.lt_trichotomy t 1252 with l | rfl | g
  · exact (never_sound 1252 35316 _ _ _ (by decide) c first t l X (by omega) (by omega) b).elim
  · refine ⟨rfl,?_⟩
    have c' := state_codes 1252 (32812+284) _ _ _ c
    have e := unique_place c' now X (by omega) (by omega) b
    omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1253 ≤ t by omega)
    have c' := state_codes 1253 (32810+284) _ _ _ c
    rw [steps_add] at b
    exact (never_sound 6939 32810 _ _ _ (by decide) c' rest j (by omega) X (by omega) (by omega) b).elim

private theorem slice (n k w j : Nat) (h : j < w) :
    (Nat.mod (Nat.shiftRight n k) (2^w)).testBit j = n.testBit (k+j) := by
  change ((n >>> k) % 2^w).testBit j = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_shiftRight]

private theorem solo_cell (w : Word) (j : Nat) :
    ungroup (solo 0 w) j = (w[j/4]?.getD 13).getLsbD (3-j%4) := by
  unfold ungroup solo
  rw [Signals.single,Signals.value,if_neg (by omega)]
  congr 2

set_option exponentiation.threshold 400 in
/-- All 304 cells are present. -/
theorem high_occurs : Occurs (steps 1252 (ungroup (paint high.before))) 0 := by
  intro i
  have c' := state_codes 1252 33096 _ _ _ highFacts.1
  have l : word.length = 76 := by decide +kernel
  have w := codes word 0
  rw [l] at w
  have hi := i.isLt
  have a := c' (17244+(303-i.val)) (by omega)
  have b := w (303-i.val) (by omega)
  have e : (code 0 word).testBit (303-i.val) = (state 1252 highRow).testBit (17244+(303-i.val)) := by
    rw [← highWord,slice _ _ _ _ (by omega)]
  rw [e] at b
  have same := a.symm.trans b
  rw [show (-16800:Int)+((1252:Nat):Int)+((33096:Nat):Int)-1-((17244+(303-i.val):Nat):Int) =
    0+i.val by omega] at same
  rw [same,show 4*(0:Int)+((4*76:Nat):Int)-1-((303-i.val:Nat):Int) = i.val by omega]
  exact solo_cell word i.val

/-! The subtractors. Forty particles are enough, as in upstream's
reduction of these collisions. -/

set_option maxRecDepth 100000 in
private theorem shortTrains : ∀ k ∈ [3,4,5], ∀ n ≤ 40,
    Interior.sweep 256 (code 0 (stage 210 2 210 (subtractor k) (B n)))
      (2^(4*(stage 210 2 210 (subtractor k) (B n)).length-127)-1) = true := by decide +kernel

theorem subtract_word (k n : Nat) (hk : k ∈ [3,4,5]) (hn : n ≤ 1250) : NoWord (subtractFixture k n) := by
  have sl : (subtractor k).length ≤ 12 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  have time : (subtractFixture k n).ticks ≤ 64 := by
    change (if k==5 then 64 else 32) ≤ 64
    split <;> decide
  have low (n : Nat) (h : n ≤ 40) (t : Nat) (ht : t < 256) (X : Int) :
      ¬Begins (steps t (ungroup (paint [(0,subtractor k),(((subtractor k).length:Int)+(2:Nat),B n)]))) X := by
    intro b
    have sz : (stage 210 2 210 (subtractor k) (B n)).length =
        422+(subtractor k).length+(B n).length := by
      simp only [stage,List.length_append,List.length_replicate]; omega
    have c := stage_codes 210 2 210 (subtractor k) (B n)
    have m := margins (A:=0) (B:=(subtractor k).length+(2:Nat)+(B n).length)
      (outside (subtractor k) (B n) 2) b.core
    have f := Interior.sweep_sound 256 (4*(stage 210 2 210 (subtractor k) (B n)).length-127)
      _ _ _ (by omega)
      (by rwa [show 4*(stage 210 2 210 (subtractor k) (B n)).length-127+127 =
        4*(stage 210 2 210 (subtractor k) (B n)).length by omega]) (shortTrains k hk n h)
    exact f t ht X (by omega) (by omega) b.core
  intro t ht X b
  by_cases small : n ≤ 40
  · exact low n small t (by omega) X b
  let a : Int := ((subtractor k).length:Int)+(2:Nat)
  let x := paint [(0,subtractor k),(a,B n)]
  change Begins (steps t (ungroup x)) X at b
  have agree (y : Int) (h : y < a+317) : x y = paint [(0,subtractor k),(a,B 40)] y := by
    change (if _ then _ else paint [(a,B n)] y) = if _ then _ else paint [(a,B 40)] y
    rw [Signals.single,Signals.single,Reduction.prefixTrain (a:=40) (b:=n) (by decide) (by omega) (y-a) (by omega)]
  by_cases left : X+285+t ≤ 4*(a+317)
  · refine low 40 (by decide) t (by omega) X (b.congr fun i l u => ?_)
    have e := Interior.steps_shift t (ungroup x)
      (ungroup (paint [(0,subtractor k),(a,B 40)])) i i (fun d dl du => by
        unfold ungroup
        rw [agree _ (by omega)])
    exact e
  let q := t/4
  have tq : t = 4*q+t%4 := by dsimp [q]; omega
  have free (m : Nat) (c : Int) : ticks m (solo c (B n)) = solo (c-m) (B n) := by
    induction m generalizing c with
    | zero => simp [ticks]
    | succ m ih =>
      rw [ticks,ih]
      exact (Signals.westMove (Signals.train_pure n) _).trans (by unfold solo; congr 3; omega)
  have away (m : Nat) (hm : m ≤ 65) (d : Int) (hd : a+100 ≤ d) :
      ticks m x d = solo (a-m) (B n) d := by
    rw [← free]
    apply ticks_local
    intro y yl _
    change paint [(0,subtractor k),(a,B n)] y = paint [(a,B n)] y
    change (if 0 ≤ y ∧ y < 0+((subtractor k).length:Int) then _ else _) = _
    rw [if_neg (by omega)]
  rw [tq,steps_add,steps_ungroup] at b
  refine moving (by omega) b fun d l _ => ?_
  change ticks (q+1) x d = ticks q x (d+1)
  rw [away _ (by omega) _ (by omega),away _ (by omega) _ (by omega)]
  unfold solo
  rw [Signals.single,Signals.single]
  congr 1; omega

/-! Statements for the list of collisions of one read. -/

/-- The word is absent, and a word that arrives from the east finds the
station clear or starts far from it. -/
def Silent (f : Fixture) : Prop :=
  NoWord f ∧ ∀ p : Port, p.fixture = f → p.disjoint → Approach p

def Known (f : Fixture) : Prop := Silent f ∨ f = high

theorem Silent.of_absent {f : Fixture} (time : 0 < f.ticks) (h : Absent f) : Silent f :=
  ⟨.of_absent h,fun p e d => Clear.of_absent d (by rw [← e] at time; exact time) (e ▸ h)⟩

private theorem wide {p : Port} {k : Nat} (h : p.fixture.before = [(0,term true 18),(352,B k)]) :
    (p.before.length:Int)+4 < p.enterAt := by
  have e : [(0,p.before),(p.enterAt,p.enter)] = [((0:Int),term true 18),(352,B k)] := h
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and] at e
  rw [e.1,e.2.1]
  decide

theorem low_silent : Silent low := by
  refine ⟨low_none,fun p e _ _ => .inr (wide (k:=4) ?_)⟩
  rw [e,shape.2.2.1,show ((term true 18).length:Int)+315 = 352 by decide]

theorem high_wide (p : Port) (e : p.fixture = high) : (p.before.length:Int)+4 < p.enterAt := by
  refine wide (k:=16) ?_
  rw [e,shape.2.2.2,show ((term true 18).length:Int)+315 = 352 by decide]

theorem high_ticks : high.ticks = 2048 := shape.2.1

theorem high_before : high.before = [(0,term true 18),(352,B 16)] := by
  rw [shape.2.2.2,show ((term true 18).length:Int)+315 = 352 by decide]

/-- The exceptional collision is not silent, so it differs from all others. -/
theorem Silent.ne_high {f : Fixture} (h : Silent f) : f ≠ high := by
  rintro rfl
  exact h.1 1252 (by rw [high_ticks]; decide) 0 high_occurs.begins

open Interior (family_0_1 family_1_1 family_2_1 family_3_1 family_4_1 family_5_1 family_6_1
  family_7_1 family_8_5 family_9_0) in
theorem transport : Encounters.Claims.TransportClaims Known := by
  have sixty : 0 < time := by decide
  have at' {f : Nat → BulkCases.Key} {lo n : Nat} (r : Run f lo n) (i : Nat) (l : lo ≤ i)
      (u : i < lo+n) (t : 0 < (BulkCases.spec (f i)).ticks) : Known (BulkCases.spec (f i)) :=
    .inl (.of_absent t (r i l u))
  refine ⟨True.intro,?_,?_,?_,at' family_9_0 0 (by decide) (by decide) sixty,
    at' family_9_0 1 (by decide) (by decide) sixty,?_⟩
  · intro n hn hm k hk
    change n ≤ 1250 at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    constructor
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hk with rfl|rfl <;> rcases hw with rfl|rfl|rfl
      · exact at' family_0_1 n hn (by omega) sixty
      · exact at' family_1_1 n hn (by omega) sixty
      · exact at' family_2_1 n hn (by omega) sixty
      · exact at' family_3_1 n hn (by omega) sixty
      · exact at' family_4_1 n hn (by omega) sixty
      · exact at' family_5_1 n hn (by omega) sixty
    · rcases hk with rfl|rfl
      · exact at' family_6_1 n hn (by omega) sixty
      · exact at' family_7_1 n hn (by omega) sixty
  · intro n hn k hk _
    refine .inl ⟨subtract_word k n hk hn,fun p e _ _ => .inl (.of_short ?_)⟩
    have b : p.before = subtractor k := by
      have := congrArg (fun f : Fixture => (f.before.head?.map Prod.snd).getD []) e
      exact this
    rw [b]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  · intro n hn hm
    exact at' family_8_5 n hn (by change n < 1241 at hm; omega) sixty
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact at' family_9_0 2 (by decide) (by decide) sixty
    · exact at' family_9_0 3 (by decide) (by decide) sixty

open Interior in
theorem writing : Encounters.Claims.WriterClaims Known := by
  intro d h b hd upper mode
  refine ⟨?_,True.intro⟩
  intro f hf
  obtain ⟨i,len,rfl⟩ := List.mem_iff_getElem.mp hf
  have size : (Manifest.writer d h b).length = if b then 6 else 8 := by cases b <;> rfl
  have pos : 0 < ((Manifest.writer d h b)[i]).ticks := by
    have t : ∀ f ∈ Manifest.writer d h b, f.ticks = ceilPow (4*(16*(h+d)+64)) := by
      have e : (Manifest.writer d h b).map Fixture.ticks =
          List.replicate (if b then 6 else 8) (ceilPow (4*(16*(h+d)+64))) := by cases b <;> rfl
      intro f hf
      have m := List.mem_map_of_mem (f:=Fixture.ticks) hf
      rw [e] at m
      exact (List.mem_replicate.mp m).2
    rw [t _ (List.getElem_mem len)]
    exact Nat.pow_pos (by decide)
  have spec : (Manifest.writer d h b)[i] = BulkCases.spec (Interior.writer h b i d) := by
    change _ = (Manifest.writer d h b)[i]?.getD _
    rw [List.getElem?_eq_getElem len]; rfl
  have at' {lo n : Nat} (r : Run (Interior.writer h b i) lo n) (l : lo ≤ d) (u : d < lo+n) :
      Known ((Manifest.writer d h b)[i]) := by
    refine .inl (.of_absent pos ?_)
    rw [spec]; exact r d l u
  have le : i < if b then 6 else 8 := size ▸ len
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,cost⟩
  · obtain rfl|rfl|rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
      simp only [if_true] at le; omega
    · exact at' family_24_1231 (by decide) (by decide)
    · exact at' family_25_1231 (by decide) (by decide)
    · exact at' family_26_1231 (by decide) (by decide)
    · exact at' family_27_1231 (by decide) (by decide)
    · exact at' family_28_1231 (by decide) (by decide)
    · exact at' family_29_1231 (by decide) (by decide)
  cases b with
  | false =>
    have cost : d+1 ≤ 1231 := cost
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
      simp only [Bool.false_eq_true,if_false] at le; omega
    · exact at' family_10_8 hd (by omega)
    · exact at' family_11_8 hd (by omega)
    · exact at' family_12_8 hd (by omega)
    · exact at' family_13_8 hd (by omega)
    · exact at' family_14_8 hd (by omega)
    · exact at' family_15_8 hd (by omega)
    · exact at' family_16_8 hd (by omega)
    · exact at' family_17_8 hd (by omega)
  | true =>
    have cost : d+10 ≤ 1231 := cost
    obtain rfl|rfl|rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
      simp only [if_true] at le; omega
    · rcases Nat.lt_trichotomy d 12 with l|rfl|g
      · exact at' family_18_8 hd (by omega)
      · exact .inl low_silent
      · exact at' family_18_13 (by omega) (by omega)
    · rcases Nat.lt_trichotomy d 12 with l|rfl|g
      · exact at' family_19_8 hd (by omega)
      · exact .inr rfl
      · exact at' family_19_13 (by omega) (by omega)
    · exact at' family_20_8 hd (by omega)
    · exact at' family_21_8 hd (by omega)
    · exact at' family_22_8 hd (by omega)
    · exact at' family_23_8 hd (by omega)

end Detector.Terminal
