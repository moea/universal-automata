import Universal.Climb

/-! Interface between a finite block certificate and the infinite plane. -/
namespace CA.Stripe

inductive Kind
  | block (l m r : Bool)
  | cap (m : Bool)
  | blank

def legal (k : Kind) (s : Int) : Prop :=
  match k with
  | .block .. => True
  | _ => 0 ≤ s

structure Valid (f : Elementary) where
  view : Kind → Int → Int → Int → Bool
  rest : Int → Int → Bool
  seed : Bool → Int → Int → Bool
  side : Bool → Bool → Int → Nat
  port : Bool → Int → Nat
  quietV : Int → Nat
  quietH : Int → Nat
  init : ∀ l m r s x y, s ≤ 0 → s % 2 = 0 → 0 ≤ x → x < 64 → 0 ≤ y → y < 128 →
    view (.block l m r) s x y = rest x y
  load : ∀ m x y, 0 ≤ x → x < 64 → 0 ≤ y → y < 128 → view (.cap m) 0 x y = seed m x y
  dark : ∀ x y, 0 ≤ x → x < 64 → 0 ≤ y → y < 128 → view .blank 0 x y = false
  step : ∀ k s x y, legal k s → 0 ≤ x → x < 64 → 0 ≤ y → y < 128 →
    view k (s+1) x y = (Rule.ofNat 81).next (view k s x y) (view k s x (y-1))
      (view k s (x+1) y) (view k s x (y+1)) (view k s (x-1) y)
  horiz : ∀ k s y, legal k s → 0 ≤ y → y < 128 → ∀ a : Int, 0 ≤ a → a < 2 →
    let l := match k with
      | .block _ m r => side r m s
      | _ => quietV s
    let r := match k with
      | .block l m _ => side m l s
      | _ => quietV s
    view k s (a-1) y = l.testBit ((y+1).toNat * 66 + a.toNat) ∧
    view k s (63+a) y = r.testBit ((y+1).toNat * 66 + a.toNat)
  vert : ∀ k s x, legal k s → 0 ≤ x → x < 64 → ∀ a : Int, 0 ≤ a → a < 2 →
    let u := match k with
      | .block l m r => port (f l m r) (s-516)
      | .cap m => port m s
      | .blank => quietH s
    let d := match k with
      | .block _ m _ => port m s
      | _ => quietH s
    view k s x (a-1) = u.testBit (a.toNat * 66 + (x+1).toNat) ∧
    view k s x (127+a) = d.testBit (a.toNat * 66 + (x+1).toNat)
  read : ∀ l m r, view (.block l m r) 4 19 127 = m

end CA.Stripe
