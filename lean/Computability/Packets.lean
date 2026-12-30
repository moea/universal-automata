import Computability.FiniteStart
import Computability.PacketBits
import Strong

/-! # Primitive recursive physical lists

Both installations start from the same pair of natural numbers, the two
sides of the compiled U15 tape. The huge fixed hardware is a constant list.
We compute the variable packets, then install the observer. Equality with
the linked lists preserves order and duplicates as well as cell values. -/

namespace CA.Effective
open Gate Primrec Rule54Lean Tag SourceMachine U15Universal

namespace Packet

private theorem filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun x => (f x).filter (p x) := by
  refine (list_foldr (h := fun x u => if p x u.1 then u.1 :: u.2 else u.2)
    hf (const []) (to₂ (Primrec.ite (Primrec.eq.comp (hp.comp fst (fst.comp snd)) (const true))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)))).of_eq ?_
  intro x
  induction f x with
  | nil => rfl
  | cons y ys ih => simp only [List.foldr_cons, List.filter_cons, ih]

/-- Nearest cells first, using exactly the width of the compiled frame. -/
def row (u : ℕ × ℕ) : List Stream15.Letter :=
  Stream15.word ((max u.1 u.2).log2 + 1) u.1 u.2

private theorem word_eq (n a b : ℕ) :
    (List.range n).map (fun i => (a.testBit i, b.testBit i)) = Stream15.word n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Stream15.word]
    simp only [Function.comp_def, Nat.testBit_zero, Nat.testBit_succ, lowbit, ih]

theorem row_prim : Primrec row := by
  have hw : Primrec (fun u : ℕ × ℕ => (max u.1 u.2).log2 + 1) :=
    nat_add.comp (log2_prim.comp (nat_max.comp fst snd)) (const 1)
  exact (list_map (list_range.comp hw) (to₂ <|
    (testBit_prim.comp (fst.comp fst) snd).pair
      (testBit_prim.comp (snd.comp fst) snd))).of_eq fun u => word_eq ((max u.1 u.2).log2 + 1) u.1 u.2

private theorem int_neg : Primrec (fun x : ℤ => -x) := by
  refine (difference.comp negPart_int toNat_int).of_eq ?_
  intro x
  omega

private theorem int_sub : Primrec₂ (fun x y : ℤ => x - y) :=
  (add_int.comp fst (int_neg.comp snd)).to₂.of_eq fun x y => (sub_eq_add_neg x y).symm

private theorem int_le : PrimrecRel (fun x y : ℤ => x ≤ y) := by
  refine (Primrec.eq.comp (toNat_int.comp (int_sub.comp fst snd)) (const 0)).of_eq ?_
  rintro ⟨x,y⟩
  dsimp
  omega

private theorem translate_prim (z : Point) : Primrec (pose z .eye) :=
  list_map Primrec.id (to₂ <| (add_int.comp (const z.1) (fst.comp snd)).pair
    (add_int.comp (const z.2) (snd.comp snd)))

/-- One H packet at the specified slot of a diagonal. -/
def shot (Q : ℕ) (a : Point) (s : ℕ) : Sites :=
  pose (alongLine a .Y (-16 - (s : ℤ) * Q)) .Y H

theorem shot_prim (Q : ℕ) : Primrec₂ (shot Q) := by
  have hd : Primrec fun u : Point × ℕ => -16 - (u.2 : ℤ) * Q := by
    refine (int_sub.comp (const (-16)) (ofNat_int.comp (nat_mul.comp snd (const Q)))).of_eq ?_
    intro u
    simp
  have hp : Primrec fun u : Point × ℕ => alongLine u.1 .Y (-16 - (u.2 : ℤ) * Q) :=
    (add_int.comp (fst.comp fst) hd).pair (add_int.comp (snd.comp fst) (int_neg.comp hd))
  exact list_map (const H) (to₂ <|
    (add_int.comp ((fst.comp hp).comp fst) (fst.comp snd)).pair
      (add_int.comp ((snd.comp hp).comp fst) (int_neg.comp (snd.comp snd))))

local instance (r : ℤ) (p q : Point) : Decidable (Close r p q) := by
  unfold Close
  infer_instance

/-- Shared description of the terminal replacement in the four linked modules. -/
def outside (r : ℕ) (p : Point) : Bool :=
  decide (¬ (Close (36 + 0) (0,0) p ∧
    (if r = 453 then -4 - 0 ≤ p.1 - p.2 else -17 - 0 ≤ p.1 + p.2)))

private theorem outside_prim (r : ℕ) : Primrec (outside r) := by
  have close : PrimrecPred fun p : Point => Close (36 + 0) (0,0) p :=
    .and (int_le.comp (const _) (add_int.comp fst snd)) <|
    .and (int_le.comp (add_int.comp fst snd) (const _)) <|
    .and (int_le.comp (const _) (int_sub.comp fst snd))
         (int_le.comp (int_sub.comp fst snd) (const _))
  have cut : PrimrecPred fun p : Point =>
      if r = 453 then -4 - 0 ≤ p.1 - p.2 else -17 - 0 ≤ p.1 + p.2 := by
    by_cases e : r = 453
    · simp only [if_pos e]; exact int_le.comp (const _) (int_sub.comp fst snd)
    · simp only [if_neg e]; exact int_le.comp (const _) (add_int.comp fst snd)
  exact (close.and cut).not.decide

def finish (r : ℕ) (aim origin : Point) (rest fixed packets : Sites) : Sites :=
  pose (-aim.1, -aim.2) .eye
    (rest ++ (pose (-origin.1, -origin.2) .eye (fixed ++ packets)).filter (outside r))

theorem finish_prim (r : ℕ) (aim origin : Point) (rest fixed : Sites) :
    Primrec (finish r aim origin rest fixed) :=
  (translate_prim _).comp <| list_append.comp (const rest) <|
    filter ((translate_prim _).comp (list_append.comp (const fixed) Primrec.id))
      ((outside_prim r).comp₂ Primrec₂.right)


/-! ## The serial layout -/
open Stream15 (Letter)

private theorem serial_encode : Primrec Stream15.Serial.encode := by
  refine (list_foldr (h := fun (_ : List Letter) (u : Letter × List Bool) =>
      true :: u.1.1 :: u.1.2 :: u.2) Primrec.id (const [])
    (to₂ <| list_cons.comp (const true) <| list_cons.comp (fst.comp (fst.comp snd)) <|
      list_cons.comp (snd.comp (fst.comp snd)) (snd.comp snd))).of_eq ?_
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [id_eq, List.foldr_cons, Stream15.Serial.encode, ih] at *

private theorem indexed : Primrec (fun xs : List Bool => xs.zipIdx) := by
  refine (list_map (list_range.comp list_length) (to₂ <|
    ((list_getD false).comp fst snd).pair snd)).of_eq ?_
  intro xs
  apply List.ext_getElem (by simp)
  intro i _ hi
  have h : i < xs.length := by simpa using hi
  rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    Nat.zero_add]

def serialDelay (xs : List Letter) := ((max 114 (36 * xs.length + 49)).log2 / 2 + 1) * 2

def slots (xs : List Letter) : List (Fin 2 × ℕ) :=
  let m := serialDelay xs
  let first := Together.atSlot (OnePort.Three.field m 0 0 0)
  (0, 2 * 2^m) :: ((Stream15.Serial.encode xs).zipIdx.filter Prod.fst).map
    (fun p => (1, first + 12 * p.2 - 1))

private theorem slots_prim : Primrec slots := by
  have hm : Primrec serialDelay :=
    nat_mul.comp (nat_add.comp (nat_div.comp (log2_prim.comp <| nat_max.comp (const 114)
      (nat_add.comp (nat_mul.comp (const 36) list_length) (const 49))) (const 2))
      (const 1)) (const 2)
  have hfirst : Primrec (fun xs => Together.atSlot (OnePort.Three.field (serialDelay xs) 0 0 0)) :=
    nat_add.comp (nat_mul.comp (const 2)
      (nat_add.comp (nat_add.comp (pow2_prim.comp hm) (const 21)) (const 0))) (const 7)
  have hs : Primrec (fun xs => (Stream15.Serial.encode xs).zipIdx.filter Prod.fst) :=
    filter (indexed.comp serial_encode) (fst.comp₂ Primrec₂.right)
  exact list_cons.comp ((const (0 : Fin 2)).pair (nat_mul.comp (const 2) (pow2_prim.comp hm)))
    (list_map hs (to₂ <| (const (1 : Fin 2)).pair <| nat_sub.comp
      (nat_add.comp (hfirst.comp fst) (nat_mul.comp (const 12) (snd.comp snd))) (const 1)))

def serial (Q : ℕ) (a : Fin 2 → Point) (u : ℕ × ℕ) : Sites :=
  (slots (row u)).flatMap fun s => shot Q (a s.1) s.2

theorem serial_prim (Q : ℕ) (a : Fin 2 → Point) : Primrec (serial Q a) :=
  list_flatMap (slots_prim.comp row_prim) (to₂ <|
    (shot_prim Q).comp ((dom_finite a).comp (fst.comp snd)) (snd.comp snd))

/-! ## The nine-line layout -/

private theorem delay_prim : Primrec Stream15.Hardware.delay :=
  nat_mul.comp (nat_add.comp (nat_div.comp (log2_prim.comp <| nat_sub.comp
    (nat_add.comp (nat_double.comp (nat_add.comp (const 12)
      (nat_mul.comp (const 3) (nat_add.comp Primrec.id (const 4))))) (const 1))
      (const 1)) (const 2)) (const 1)) (const 2)

/-- Each linked layout has its own declaration for the same little-endian fold. -/
private theorem numeric_prim (num : (Letter → Bool) → List Letter → ℕ)
    (nil : ∀ f, num f [] = 0)
    (cons : ∀ f x xs, num f (x :: xs) = 2 * num f xs + (f x).toNat)
    (f : Letter → Bool) : Primrec (num f) := by
  have fold : Primrec (fun xs : List Letter =>
      xs.foldr (fun x n => 2 * n + (f x).toNat) 0) :=
    list_foldr (h := fun _ (p : Letter × ℕ) => 2 * p.2 + (f p.1).toNat) Primrec.id (const 0)
      (to₂ (nat_add.comp (nat_double.comp (snd.comp snd))
        ((dom_finite (fun x => (f x).toNat)).comp (fst.comp snd))))
  refine fold.of_eq ?_
  intro xs
  induction xs with
  | nil => exact (nil f).symm
  | cons x xs ih => rw [List.foldr_cons, ih, cons]

def launch (Q : ℕ) (a : Point) (xs : List Letter) (i : ℕ) :=
  shot Q a (2 ^ Stream15.Hardware.delay xs.length + 3 * i)

private theorem launch_prim (Q : ℕ) (a : Point) : Primrec₂ (launch Q a) :=
  (shot_prim Q).comp (const a) (nat_add.comp
    (pow2_prim.comp (delay_prim.comp (list_length.comp fst))) (nat_mul.comp (const 3) snd))

/-- The constant header leaves five potentially occupied lanes. -/
def nine (Q : ℕ) (a : Fin 10 → Point) (num : (Letter → Bool) → List Letter → ℕ)
    (xs : List Letter) : Sites :=
  let I := List.range xs.length
  launch Q (a 0) xs 0 ++ I.flatMap (launch Q (a 6) xs) ++
    launch Q (a 7) xs (xs.length - 1) ++
    (I.filter (num Prod.fst xs).testBit).flatMap (launch Q (a 8) xs) ++
    (I.filter (num Prod.snd xs).testBit).flatMap (launch Q (a 9) xs)

theorem nine_prim (Q : ℕ) (a : Fin 10 → Point) (num : (Letter → Bool) → List Letter → ℕ)
    (nil : ∀ f, num f [] = 0)
    (cons : ∀ f x xs, num f (x :: xs) = 2 * num f xs + (f x).toNat) :
    Primrec (nine Q a num) := by
  have indices := list_range.comp (list_length (α := Letter))
  have bits (f : Letter → Bool) : Primrec fun xs =>
      (List.range xs.length).filter (num f xs).testBit :=
    filter indices (to₂ (testBit_prim.comp ((numeric_prim num nil cons f).comp fst) snd))
  exact list_append.comp
    (list_append.comp
      (list_append.comp
        (list_append.comp ((launch_prim Q (a 0)).comp Primrec.id (const 0))
          (list_flatMap indices (launch_prim Q (a 6))))
        ((launch_prim Q (a 7)).comp Primrec.id (nat_sub.comp list_length (const 1))))
      (list_flatMap (bits Prod.fst) (launch_prim Q (a 8))))
    (list_flatMap (bits Prod.snd) (launch_prim Q (a 9)))

end Packet

open Packet

set_option maxHeartbeats 1200000 in
theorem serial_sites_prim (h : Strong.Host) :
    ∃ f : ℕ × ℕ → Sites, Primrec f ∧
      ∀ {N : ℕ} (M : Machine (Fin N)) (z : Fin N × Tape),
        f ((compile M 0 z).left, (compile M 0 z).right) = Strong.sites .serial h M z := by
  cases h
  · refine ⟨_, (finish_prim 453 _root_.Strong.Serial453.CA.AnyTick.aim
      _root_.Strong.Serial453.CA.Gate.Node.observeOrigin
      (_root_.Strong.Serial453.CA.AnyTick.rest 0)
      _root_.Strong.Serial453.CA.SerialLine.Planar.fixedSites).comp
      (serial_prim _root_.Strong.Serial453.CA.Fabric.Q
        (_root_.Strong.Serial453.CA.SerialLoader.anchor
          (_root_.Strong.Serial453.CA.Gate.Node.translate 1))), ?_⟩
    intros
    rfl
  · refine ⟨_, (finish_prim 461 _root_.Strong.Serial461.CA.AnyTick.aim
      _root_.Strong.Serial461.CA.Gate.Node.observeOrigin
      (_root_.Strong.Serial461.CA.AnyTick.rest 0)
      _root_.Strong.Serial461.CA.SerialLine.Planar.fixedSites).comp
      (serial_prim _root_.Strong.Serial461.CA.Fabric.Q
        (_root_.Strong.Serial461.CA.SerialLoader.anchor
          (_root_.Strong.Serial461.CA.Gate.Node.translate 1))), ?_⟩
    intros
    rfl


set_option maxHeartbeats 1200000 in
/-- The four physical lists are primitive recursive in the compiled tape.
The final equalities are definitional, down to packet order and duplicates. -/
theorem sites_prim (l : Strong.Layout) (h : Strong.Host) :
    ∃ f : ℕ × ℕ → Sites, Primrec f ∧
      ∀ {N : ℕ} (M : Machine (Fin N)) (z : Fin N × Tape),
        f ((compile M 0 z).left, (compile M 0 z).right) = Strong.sites l h M z := by
  cases l with
  | serial => exact serial_sites_prim h
  | nine =>
    cases h
    · refine ⟨_, (finish_prim 453 _root_.Strong.Nine453.CA.AnyTick.aim
        _root_.Strong.Nine453.CA.Gate.Node.observeOrigin
        (_root_.Strong.Nine453.CA.AnyTick.rest 0)
        _root_.Strong.Nine453.CA.Gate.Node.System.fixedSites).comp
        ((nine_prim _root_.Strong.Nine453.CA.Fabric.Q
          (_root_.Strong.Nine453.CA.Loader.anchor (_root_.Strong.Nine453.CA.Gate.Node.translate 1))
          _root_.Strong.Nine453.CA.Loader.numeric (fun _ => rfl)
          (fun _ _ _ => rfl)).comp row_prim), ?_⟩
      intros
      rfl
    · refine ⟨_, (finish_prim 461 _root_.Strong.Nine461.CA.AnyTick.aim
        _root_.Strong.Nine461.CA.Gate.Node.observeOrigin
        (_root_.Strong.Nine461.CA.AnyTick.rest 0)
        _root_.Strong.Nine461.CA.Gate.Node.System.fixedSites).comp
        ((nine_prim _root_.Strong.Nine461.CA.Fabric.Q
          (_root_.Strong.Nine461.CA.Loader.anchor (_root_.Strong.Nine461.CA.Gate.Node.translate 1))
          _root_.Strong.Nine461.CA.Loader.numeric (fun _ => rfl)
          (fun _ _ _ => rfl)).comp row_prim), ?_⟩
      intros
      rfl

end CA.Effective
