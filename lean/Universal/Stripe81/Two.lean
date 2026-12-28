import Universal.Stripe81.TwoFinite

/-! Signed clocks and infinite assembly for two additional cells.
Adapted from Universal.Stripe81.Certificate and Universal.Stripe81.Assemble. -/
namespace CA.Stripe.Two
open Pulse

def legal (k : Tile) (s : Int) : Prop :=
  match k with
  | .block .. => True
  | _ => 0 ≤ s

def index (s : Int) : Nat :=
  if s < 0 then (s%2).toNat else
  if s < 528 then s.toNat else 528 + ((s-528)%6).toNat

def tag (k : Tile) (s : Int) := if s < 0 then waiting else k

def snapshot (k : Tile) (s : Int) := frame (tag k s) (index s)

private theorem limit (s : Int) : index s ≤ 534 := by
  unfold index
  split
  · omega
  · split <;> omega

private theorem advance (k : Tile) (ha : allowed k) (s : Int) (h : legal k s) :
    snapshot k (s+1) = box.next host (sides (tag k s)) (index s) (snapshot k s) := by
  change frame (tag k (s+1)) (index (s+1)) = frame (tag k s) (index s + 1)
  by_cases neg : s < 0
  · rw [show tag k s = waiting by simp [tag, neg]]
    by_cases e : s = -1
    · subst s
      cases k with
      | block l m r => exact (same l m r).trans (rest).symm
      | _ => simp [legal] at h
    rw [show tag k (s+1) = waiting by simp [tag, show s+1 < 0 by omega]]
    rcases (show index (s+1) = index s + 1 ∨ index (s+1) = 0 ∧ index s = 1 by
      simp only [index, ite_eq_left neg, ite_eq_left (show s+1 < 0 by omega)]
      omega) with a | ⟨a,b⟩
    · rw [a]
    · rw [a,b]; exact (rest).symm
  · simp only [tag, ite_eq_right neg, ite_eq_right (show ¬ s+1 < 0 by omega)]
    rcases (show index (s+1) = index s + 1 ∨ index (s+1) = 528 ∧ index s = 533 by
      simp only [index, ite_eq_right neg, ite_eq_right (show ¬ s+1 < 0 by omega)]
      split <;> split <;> omega) with a | ⟨a,b⟩
    · rw [a]
    · rw [a,b]; exact (verified k ha).2.symm

private def borders (k : Tile) (s : Int) := (west k s, east k s, north k s, south k s)

private theorem pre {s a : Int} (x w : Nat) (h : s < a) :
    trail s a x w = 0 := ite_eq_left h

private theorem post {s a : Int} (x w : Nat) (h : a < s) :
    trail s a x w = if s%2 = 0 then x else w := by
  simp [trail, show ¬ s < a by omega, show s ≠ a by omega]

private theorem edge_pre (r m : Pulse) (s : Int) (h : s ≤ 1) :
    edge r m s = quietV s := by
  unfold edge
  have hd : 0 ≤ delay m := by unfold delay; split <;> decide
  split <;> simp (disch := omega) [wire, pre]

private theorem port_pre (m : Pulse) (s : Int) (h : s ≤ 0) :
    joinPort m s = port false s := by
  have hd : 0 ≤ delay m := by unfold delay; split <;> decide
  have hp : (s-delay m)%2 = s%2 := by unfold delay; split <;> omega
  simp (disch := omega) [joinPort, port, quietH, hp, pre]

private theorem early (l m r : Pulse) (s : Int) (h : s < 0) :
    borders waiting (index s) = borders (.block l m r) s := by
  have he : (s-516)%2 = s%2 := by omega
  rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with p | p <;>
    simp (disch := omega) [borders, waiting, index, h, p, west, east, north,
      south, edge_pre, port_pre, show ∀ t, joinPort off t = port false t by
        intro t; simp [joinPort,delay], port, quietH, quietV, he]

private theorem edge_post (r m : Pulse) (s t : Int) (hs : 528 ≤ s) (ht : 528 ≤ t)
    (hp : s%2 = t%2) : edge r m s = edge r m t := by
  have hd : delay m ≤ 4 := by unfold delay; split <;> decide
  have par : (s-delay m)%2 = (t-delay m)%2 := by omega
  have par' : (s-4)%2 = (t-4)%2 := by omega
  unfold edge
  split <;> simp (disch := omega) [wire, post, quietV, hp, par, par']

private theorem port_post (m : Pulse) (s t : Int) (hs : 12 ≤ s) (ht : 12 ≤ t)
    (hp : s%2 = t%2) : joinPort m s = joinPort m t := by
  have hd : delay m ≤ 4 := by unfold delay; split <;> decide
  have par : (s-delay m)%2 = (t-delay m)%2 := by omega
  simp (disch := omega) [joinPort, port, quietH, post, par]

private theorem settled (k : Tile) (s t : Int) (hs : 528 ≤ s) (ht : 528 ≤ t)
    (hp : s%2 = t%2) : borders k s = borders k t := by
  have pp (m) := port_post m s t (by omega) (by omega) hp
  have pp' (m) := port_post m (s-516) (t-516) (by omega) (by omega) (by omega)
  have e (r m) := edge_post r m s t hs ht hp
  cases k <;> simp [borders, west, east, north, south, e, pp, pp', quietH, quietV, hp]

private theorem times (k : Tile) (s : Int) (h : legal k s) :
    borders (tag k s) (index s) = borders k s := by
  unfold tag
  split
  · cases k with
    | block l m r => exact early l m r s (by omega)
    | _ => simp [legal] at h; omega
  · by_cases e : s < 528
    · rw [show (index s : Int) = s by simp [index, e, show ¬ s < 0 by omega]; omega]
    · apply settled <;> try omega
      all_goals simp only [index, ite_eq_right e, ite_eq_right (show ¬ s < 0 by omega)] <;> omega

def view (k : Tile) (s : Int) := box.cell (snapshot k s)

private theorem agrees (k : Tile) (s : Int) (a : allowed k) (_h : legal k s) :
    box.seamsOk (sides (tag k s)) (index s) (snapshot k s) = true := by
  have okTag : allowed (tag k s) := by unfold tag; split; exact rfl; exact a
  exact (verified _ okTag).1 _ (limit s)

private theorem horiz (k : Tile) (s : Int) (y : Int) (a : allowed k) (h : legal k s)
    (y0 : 0 ≤ y) (y1 : y < 128) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    view k s (d-1) y = (west k s).testBit ((y+1).toNat * 66 + d.toNat) ∧
    view k s (63+d) y = (east k s).testBit ((y+1).toNat * 66 + d.toNat) := by
  have hv := getH (agrees k s a h) y y0 y1 d d0 d1
  have eq := times k s h
  simp only [borders, Prod.mk.injEq] at eq
  simp only [sides, eq.1, eq.2.1] at hv
  exact hv

private theorem vert (k : Tile) (s : Int) (x : Int) (a : allowed k) (h : legal k s)
    (x0 : 0 ≤ x) (x1 : x < 64) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    view k s x (d-1) = (north k s).testBit (d.toNat * 66 + (x+1).toNat) ∧
    view k s x (127+d) = (south k s).testBit (d.toNat * 66 + (x+1).toNat) := by
  have hv := getV (agrees k s a h) x x0 x1 d d0 d1
  have eq := times k s h
  simp only [borders, Prod.mk.injEq] at eq
  simp only [sides, eq.2.2.1, eq.2.2.2] at hv
  exact hv

/-- Every late pulse is immediately preceded in source order by an on-time pulse. -/
private theorem preserve (a b c d : Pulse) :
    compatible a b → compatible b c → compatible c d →
    compatible (nextPulse a b c) (nextPulse b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def signals (a : Int → Bool) : Nat → Int → Pulse
  | 0, i => encode (a i)
  | n+1, i => nextPulse (signals a n (i-1)) (signals a n i) (signals a n (i+1))

theorem invariant (a : Int → Bool) (n : Nat) (i : Int) :
    compatible (signals a n i) (signals a n (i+1)) := by
  induction n generalizing i with
  | zero => simp only [signals]; cases a i <;> cases a (i+1) <;> decide
  | succ n ih =>
    simp only [signals, Int.add_sub_cancel]
    apply preserve _ _ _ _ _ (ih i) (ih (i+1))
    simpa using ih (i-1)

theorem decode (a : Int → Bool) (k : Nat) (i : Int) :
    readBit (signals a k i) = iter rule54 k a i := by
  induction k generalizing i with
  | zero => change readBit (encode (a i)) = a i; cases a i <;> rfl
  | succ k ih =>
    rw [iter_add]
    change readBit (nextPulse _ _ _) = local54 (iter rule54 k a (i-1))
        (iter rule54 k a i) (iter rule54 k a (i+1))
    have h (l m r : Pulse) :
        readBit (nextPulse l m r) = local54 (readBit l) (readBit m) (readBit r) := by
      cases l <;> cases m <;> cases r <;> decide
    rw [h, ih, ih, ih]

private def tile (a : Int → Bool) (i j : Int) : Tile :=
  if j ≤ 0 then
    let b := signals a (-j).toNat
    .block (b (-i-1)) (b (-i)) (b (-i+1))
  else if j = 1 then .cap (a (-i)) else .blank

theorem tile_ok (a : Int → Bool) (i j : Int) : allowed (tile a i j) := by
  unfold tile
  split
  · simp only [allowed, Bool.and_eq_true]
    exact ⟨by simpa using invariant a (-j).toNat (-i-1), invariant a _ _⟩
  · split <;> rfl

private def phase (j : Int) (t : Nat) : Int :=
  if j ≤ 0 then (t : Int) + 516*j else t

private theorem validTime (a : Int → Bool) (i j : Int) (t : Nat) :
    legal (tile a i j) (phase j t) := by
  unfold tile phase
  split
  · trivial
  · split <;> exact Int.natCast_nonneg t

private def ev (a : Int → Bool) (i j : Int) (t : Nat) :=
  view (tile a i j) (phase j t)

/- The two adjacent views agree on both cells straddling a seam. Horizontal
neighbours use the same two incoming pulses, in reverse spatial order. -/
private theorem across (a : Int → Bool) (i j : Int) (t : Nat)
    (y : Int) (y0 : 0 ≤ y) (y1 : y < 128) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    ev a i j t (63+d) y = ev a (i+1) j t (d-1) y := by
  refine (horiz _ _ y (tile_ok a _ _) (validTime a i j t) y0 y1 d d0 d1).2.trans
    (Eq.trans ?_ (horiz _ _ y (tile_ok a _ _) (validTime a (i+1) j t) y0 y1 d d0 d1).1.symm)
  by_cases h : j ≤ 0
  · simp only [tile, west, east, ite_eq_left h, show -(i+1) = -i-1 by omega,
      show -i-1+1 = -i by omega]
  · by_cases h' : j = 1
    · simp only [tile, west, east, ite_eq_right h, ite_eq_left h']
    · simp only [tile, west, east, ite_eq_right h, ite_eq_right h']

/- For two consecutive generations, the output of the lower strip is the
central pulse of the upper strip. Its port runs 516 ticks behind. -/
private theorem along (a : Int → Bool) (i j : Int) (t : Nat)
    (x : Int) (x0 : 0 ≤ x) (x1 : x < 64) (d : Int) (d0 : 0 ≤ d) (d1 : d < 2) :
    ev a i j t x (127+d) = ev a i (j+1) t x (d-1) := by
  refine (vert _ _ x (tile_ok a _ _) (validTime a i j t) x0 x1 d d0 d1).2.trans
    (Eq.trans ?_ (vert _ _ x (tile_ok a _ _) (validTime a i (j+1) t) x0 x1 d d0 d1).1.symm)
  rcases (show j < 0 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | rfl | rfl | h
  · have e : signals a (-j).toNat = signals a ((-(j+1)).toNat+1) := by
      rw [show (-j).toNat = (-(j+1)).toNat + 1 by omega]
    simp only [tile, north, south, phase, ite_eq_left (show j ≤ 0 by omega), ite_eq_left (show j+1 ≤ 0 by omega),
      e, show (t : Int) + 516*(j+1) - 516 = t + 516*j by omega]
    rfl
  · simp [tile, phase, signals, north, south]
  · rfl
  · simp only [tile, north, south, phase, ite_eq_right (show ¬ j ≤ 0 by omega), ite_eq_right (show ¬ j+1 ≤ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega), ite_eq_right (show j+1 ≠ 1 by omega)]

private theorem tiling (a : Int → Bool) (G : Nat) :
    Tiling (Rule.ofNat 81) 64 128 G (ev a) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j t x y _ x0 x1 y0 y1
    have e : phase j (t+1) = phase j t + 1 := by unfold phase; split <;> omega
    unfold ev
    rw [e]
    unfold view
    rw [advance _ (tile_ok a _ _) _ (validTime a i j t)]
    exact Shape.cell_next (Shape.box_ok 64 128 (by decide) (by decide))
      host _ _ _ x y x0 x1 y0 y1
  · intro i j t y _ y0 y1
    exact across a i j t y y0 y1 1 (by decide) (by decide)
  · intro i j t y _ y0 y1
    have e := across a (i-1) j t y y0 y1 0 (by decide) (by decide)
    rw [show i-1+1 = i by omega] at e
    exact e.symm
  · intro i j t x _ x0 x1
    exact along a i j t x x0 x1 1 (by decide) (by decide)
  · intro i j t x _ x0 x1
    have e := along a i (j-1) t x x0 x1 0 (by decide) (by decide)
    rw [show j-1+1 = j by omega] at e
    exact e.symm

def picture (u : Bool) (x y : Int) : Bool :=
  if y / 128 ≤ 0 then box.cell (frame waiting 0) x (y % 128)
  else if y / 128 = 1 then box.cell (frame (.cap u) 0) x (y % 128) else false

private theorem begins (a : Int → Bool) :
    (fun x y => picture (a (-(x / 64))) (x % 64) y) = whole 64 128 (ev a) 0 := by
  funext x y
  simp only [whole, picture, ev, tile, phase]
  symm
  split
  · rename_i h
    by_cases e : y/128 = 0
    · simp only [e, Int.mul_zero, view]
      exact congrArg (fun w => box.cell w _ _) (same _ _ _)
    · simp [view, snapshot, index, tag, show 516*(y/128)<0 by omega,
        show (516*(y/128))%2=0 by omega]
  · split
    · rfl
    · change box.cell (frame .blank 0) _ _ = false
      rw [dark]; simp [Shape.cell, cellAt]

/-- The two additional cells suffice for the same readout for all initial rows. -/
theorem readout (a : Int → Bool) (k : Nat) (i : Int) :
    iter (Rule.ofNat 81).ca.step (516*k+4)
      (fun x y => picture (a (-(x / 64))) (x % 64) y) (64 * (-i) + 19) (127 - 128 * k) =
      iter rule54 k a i := by
  rw [begins, (tiling a (516*k+4)).whole_eq _ (Nat.le_refl _)]
  simp only [whole, show (64 * (-i) + 19) / 64 = -i by omega,
    show (64 * (-i) + 19) % 64 = 19 by omega,
    show (127 - 128 * (k : Int)) / 128 = -(k : Int) by omega,
    show (127 - 128 * (k : Int)) % 128 = 127 by omega,
    ev, tile, phase, ite_eq_left (show -(k : Int) ≤ 0 by omega),
    show (↑(516*k+4 : Nat) : Int) + 516 * (-(k : Int)) = 4 by omega,
    Int.neg_neg, Int.toNat_natCast]
  exact (pixel _ _ _).trans (decode a k i)

theorem runs : RunsRule54With (Rule.ofNat 81) 64 128 516 4 0 19 false := by
  refine ⟨by decide, by decide, by decide, by decide, false, picture, ?_, ?_, ?_⟩
  · intro x y hy
    simp only [picture, ite_eq_left (show y / 128 ≤ 0 by omega),
      ite_eq_left (show (y - (↑(128 : Nat) : Int)) / 128 ≤ 0 by omega),
      show (y - (↑(128 : Nat) : Int)) % 128 = y % 128 by omega, and_self]
  · intro u x y hy
    simp only [picture, ite_eq_right (show ¬ y / 128 ≤ 0 by omega), ite_eq_right (show y / 128 ≠ 1 by omega)]
  · intro a k i
    simp only [Int.zero_mul, Int.zero_sub, Bool.false_xor]
    exact readout a k i

theorem exchanged : RunsRule54With (Rule.ofNat 1887) 64 128 516 4 0 19 true := by
  rw [exchange81]
  exact runs.exch

#print axioms exchanged
#print axioms readout
#print axioms runs

end CA.Stripe.Two
