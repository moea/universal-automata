import CircuitStripe
import UnrestrictedDirect
import IntrinsicAlarm

/-! Convert the concrete starting planes to fixed finite substitution
tables, and handle both polarities of each observer. -/
namespace CA.Weak.CircuitOccurrence

def brick (W H : Nat) (rest : Int → Int → Bool) (seed : Bool → Config Bool)
    (a : Rule54.Row) : Config Bool := fun x y =>
  if y / (H:Int) ≤ 0 then rest (x%W) (y%H)
  else if y/H = 1 then seed (a (-(x/W))) (x%W) (y%H) else false

theorem painted {W H : Nat} (hw : 0 < W) (hh : 0 < H) (rest : Config Bool)
    (seed : Bool → Config Bool) :
    ∃ s : Stamp, ∀ a, s.paint a = brick W H rest seed a := by
  let pic := fun (u : Bool) (x y : Int) =>
    if y / (H:Int) ≤ 0 then rest x (y%H)
    else if y/H = 1 then seed u x (y%H) else false
  let s : Stamp := ⟨W,H,by omega,by omega,true,.tower,1,by decide,fun _ b _ _ x y => pic b x y⟩
  refine ⟨s,fun a => tower_layout (z:=false) hw hh pic ?_ ?_ a⟩
  · intro x y hy
    have hH : 0 < (H:Int) := by omega
    have h : y / (H:Int) ≤ 0 := by
      have := Int.ediv_lt_of_lt_mul hH (show y < 1*(H:Int) by omega)
      omega
    have h' : (y-H) / (H:Int) ≤ 0 := by
      have := Int.ediv_lt_of_lt_mul hH (show y-H < 1*(H:Int) by omega)
      omega
    simp only [pic,if_pos h,if_pos h',Int.sub_emod_right,and_self]
  · intro u x y hy
    have h : 2 ≤ y / (H:Int) := Int.le_ediv_of_mul_le (by omega) (by omega)
    simp only [pic,if_neg (show ¬ y/(H:Int) ≤ 0 by omega),
      if_neg (show y/(H:Int) ≠ 1 by omega)]

private theorem stripe_painted : ∃ s : Stamp, ∀ a, s.paint a = Stripe81.plane a :=
  painted (W:=64) (H:=128) (by decide) (by decide)
    (CA.Stripe.valid .r54).rest (CA.Stripe.valid .r54).seed

private theorem wire_painted (T : Tower) (hw : 0 < T.b.W) (hh : 0 < T.b.H) : ∃ s : Stamp, ∀ a, s.paint a = T.plane a :=
  painted hw hh (T.b.cell T.rest) (fun b => T.b.cell (T.cap b))

/-- Only the caps consult the source row. Two compiled rows have
identical tails in absolute phase, even when their middle lengths differ. -/
def Common (s : Stamp) : Prop :=
  ∀ z v, Alarm.Outside (Occurrence.start s z) (Occurrence.start s v)

private theorem common_brick {W H : Nat} (hw : 0 < W) (hh : 0 < H)
    {rest : Config Bool} {seed : Bool → Config Bool} {s : Stamp}
    (e : ∀ a, s.paint a = brick W H rest seed a) : Common s := by
  intro z v
  let u := Detector.input z.machine (z.state,z.tape)
  let u' := Detector.input v.machine (v.state,v.tape)
  let R := max (Detector.rightEnd u) (Detector.rightEnd u')
  let B := max (R * W) (2 * (H:Int))
  refine ⟨B.toNat,fun x y out => ?_⟩
  rw [Occurrence.start,Occurrence.start,e,e]
  simp only [brick]
  split
  · rfl
  · split
    · rename_i cap
      have pos : 0 < (H:Int) := by omega
      have yl := Int.emod_add_mul_ediv y (H:Int)
      have ym := Int.emod_nonneg y (show (H:Int) ≠ 0 by omega)
      have yu := Int.emod_lt_of_pos y pos
      rw [cap,Int.mul_one] at yl
      have ends : -(x/(W:Int)) ≤ 3 ∨ R ≤ -(x/(W:Int)) := by
        have l : R * W ≤ B := Int.le_max_left _ _
        have h : 2 * (H:Int) ≤ B := Int.le_max_right _ _
        by_cases negx : x < -B
        · right
          have a : x < -R * (W:Int) := by rw [Int.neg_mul]; omega
          have := Int.ediv_lt_of_lt_mul (show 0 < (W:Int) by omega) a
          omega
        · left
          have := Int.ediv_nonneg (show 0 ≤ x by omega) (show 0 ≤ (W:Int) by omega)
          omega
      exact congrArg (fun b => seed b (x%W) (y%H)) (queue_agrees u u' _ ends)
    · rfl

def Recognises (r : Rule) : Prop :=
  ∃ (s : Stamp) (c : Chart), c.guards.length ≤ 4 ∧ Common s ∧
    ∀ z : Instance, z.halts ↔ c.hit r (Occurrence.start s z)

theorem Recognises.exchange {r : Rule} (h : Recognises r) : Recognises r.exch := by
  obtain ⟨s,c,h,tails,b⟩ := h
  refine ⟨s.flip,c.flip,?_,?_,fun z => ?_⟩
  · simpa [Chart.flip] using h
  · intro z v
    obtain ⟨n,eq⟩ := tails z v
    exact ⟨n,fun x y h => congrArg Bool.not (eq x y h)⟩
  · change z.halts ↔ c.flip.hit r.exch (neg (Occurrence.start s z))
    rw [Chart.flip_hit]
    exact b z

theorem stripe : Recognises (Rule.ofNat 81) := by
  obtain ⟨s,e⟩ := stripe_painted
  refine ⟨s,Stripe81.chart Stripe81.guards,by decide,
    common_brick (W:=64) (H:=128) (rest:=(CA.Stripe.valid .r54).rest)
      (seed:=(CA.Stripe.valid .r54).seed) (by decide) (by decide) e,fun z => ?_⟩
  rw [Occurrence.start,e]
  exact Stripe81.unrestricted z

theorem wire {T : Tower} {n : Nat} {c : Chart} {m : Masks}
    (v : T.Valid (Rule.ofNat n) local54)
    (model : Model c m (Rule.ofNat n) T.plane) (ok : Aligned c m)
    (limit : c.guards.length ≤ 4) : Recognises (Rule.ofNat n) := by
  obtain ⟨hw,hh⟩ := T.b.ok_pos v.shape
  obtain ⟨s,e⟩ := wire_painted T hw hh
  refine ⟨s,c,limit,common_brick (rest:=T.b.cell T.rest)
    (seed:=fun b => T.b.cell (T.cap b)) hw hh e,fun z => ?_⟩
  rw [Occurrence.start,e]
  exact halting model ok z

end CA.Weak.CircuitOccurrence
