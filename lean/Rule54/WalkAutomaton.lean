import WalkRules
import AffineAutomaton

/-! Binary sections of an exact-length walk. Splitting each step count
into its low bit and its high part leaves a time carry from 0 to 5.
For each carry store the union of the possible source planes. Its
complement can then be tested at the same anchor as every other site. -/
namespace CA.Walk
open GridCarry FiniteOrbit
open Affine (Tame pack unpack cells)

abbrev Bank := List (List Bool)

private def planes (R p : Nat) (f : Nat → Config Bool) : Bank :=
  List.ofFn fun b : Fin 6 => pack R p (f b.val)

private theorem lookup {R p b : Nat} (hb : b < 6) (f : Nat → Config Bool) :
    (planes R p f).getD b [] = pack R p (f b) := by
  simp only [planes,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hb,Option.getD_some]

def BankHit (mode : Kind) (R p : Nat) (a : Bank) (x y : Int) (t : Nat) : Prop :=
  ∃ b : Nat, b < 6 ∧ ∃ v : V, Span (moves mode) v ∧ (b:Int)+v.t = t ∧
    unpack R p (a.getD b []) (x+v.x) (y+v.y) = true

private def layer (mode : Kind) (R p : Nat) (a : Bank) (i j : Int) (k h : Nat) : Config Bool :=
  fun x y => (List.range 6).any fun b => (GridCarry.digits (moves mode)).any fun d =>
    decide (2*(h:Int)+k = b+d.t) &&
      unpack R p (a.getD b []) (2*x+(i+d.x)) (2*y+(j+d.y))

private theorem layer_iff (mode : Kind) (R p : Nat) (a : Bank) (i j : Int) (k h : Nat)
    (x y : Int) : layer mode R p a i j k h x y = true ↔
    ∃ b : Nat, b < 6 ∧ ∃ d ∈ GridCarry.digits (moves mode), 2*(h:Int)+k = b+d.t ∧
      unpack R p (a.getD b []) (2*x+(i+d.x)) (2*y+(j+d.y)) = true := by
  simp [layer,List.any_eq_true]

private theorem layer_tame {R p : Nat} (pos : 0 < R) (hp : 0 < p) (mode : Kind)
    (a : Bank) {i j : Int} (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1)
    (k h : Nat) : Tame R p (layer mode R p a i j k h) := by
  intro x z y w hx hy
  apply Bool.eq_iff_iff.mpr
  simp only [layer_iff]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  have bounds := digit_bounds mode d hd
  rw [Affine.unpack_tame hp _ _ _ _ _
    (Affine.scaled pos hx (by omega : -1 ≤ i+d.x) (by omega))
    (Affine.scaled pos hy (by omega : -1 ≤ j+d.y) (by omega))]

private def nextBank (mode : Kind) (R p : Nat) (a : Bank) (i j : Int) (k : Nat) :=
  planes R p (layer mode R p a i j k)

theorem nextBank_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (mode : Kind) (a : Bank)
    {i j : Int} {k : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1)
    (k1 : k ≤ 1) (x y : Int) (t : Nat) :
    BankHit mode R p (nextBank mode R p a i j k) x y t ↔
    BankHit mode R p a (2*x+i) (2*y+j) (2*t+k) := by
  have readLayer (h : Nat) (hh : h < 6) :
      unpack R p ((nextBank mode R p a i j k).getD h []) = layer mode R p a i j k h := by
    rw [nextBank,lookup hh,Affine.unpack_pack hp (layer_tame pos hp mode a i0 i1 j0 j1 k h)]
  constructor
  · rintro ⟨h,hh,v,hv,ht,read⟩
    rw [readLayer h hh,layer_iff] at read
    obtain ⟨b,hb,d,hd,carry,bit⟩ := read
    refine ⟨b,hb,shift v 2 d,high hd hv,?_,?_⟩
    · dsimp [shift]; omega
    · dsimp [shift]
      rwa [show 2*x+i+(2*v.x+d.x) = 2*(x+v.x)+(i+d.x) by omega,
        show 2*y+j+(2*v.y+d.y) = 2*(y+v.y)+(j+d.y) by omega]
  · rintro ⟨b,hb,q,⟨bound,hq⟩,ht,bit⟩
    obtain ⟨d,hd,v,hv,rfl⟩ := low hq
    dsimp [shift] at ht bit
    have limits := digit_bounds mode d hd
    let h := ((t:Int)-v.t).toNat
    have hh : h < 6 := by dsimp [h]; omega
    refine ⟨h,hh,v,⟨_,hv⟩,by dsimp [h]; omega,?_⟩
    rw [readLayer h hh,layer_iff]
    refine ⟨b,hb,d,hd,by dsimp [h]; omega,?_⟩
    rwa [show 2*(x+v.x)+(i+d.x) = 2*x+i+(2*v.x+d.x) by omega,
      show 2*(y+v.y)+(j+d.y) = 2*y+j+(2*v.y+d.y) by omega]

private def initialBank (R p : Nat) (c : Config Bool) :=
  planes R p (fun b => if b = 0 then c else fun _ _ => false)

private theorem initialBank_iff {R p : Nat} (hp : 0 < p) (mode : Kind)
    {c : Config Bool} (hc : Tame R p c) (x y : Int) (t : Nat) :
    BankHit mode R p (initialBank R p c) x y t ↔ Hit mode c x y t := by
  have zeroLayer : unpack R p ((initialBank R p c).getD 0 []) = c := by
    rw [initialBank,lookup (by decide : 0 < 6)]
    exact Affine.unpack_pack hp hc
  constructor
  · rintro ⟨b,hb,v,hv,ht,bit⟩
    by_cases e : b = 0
    · subst b
      exact ⟨v,hv,by omega,by rwa [zeroLayer] at bit⟩
    · have empty : Tame R p (fun _ _ => false) := fun _ _ _ _ _ _ => rfl
      rw [initialBank,lookup hb,if_neg e,Affine.unpack_pack hp empty] at bit
      contradiction
  · rintro ⟨v,hv,ht,bit⟩
    exact ⟨0,by decide,v,hv,by omega,by rwa [zeroLayer]⟩

private theorem bank_zero (mode : Kind) (R p : Nat) (a : Bank) (x y : Int) :
    BankHit mode R p a x y 0 ↔ unpack R p (a.getD 0 []) x y = true := by
  constructor
  · rintro ⟨b,_,v,hv,ht,bit⟩
    obtain rfl := at_zero hv (by omega)
    have e : b = 0 := by dsimp [zero] at ht; omega
    simpa [e,zero] using bit
  · intro bit
    exact ⟨0,by decide,zero,⟨0,trivial_rep _⟩,rfl,by simpa [zero] using bit⟩

structure State where
  flip : Bool
  tests : List (Bank × Bool)
  deriving DecidableEq

def Matches (mode : Kind) (R p : Nat) (s : State) (x y : Int) (t : Nat) : Prop :=
  ∀ a ∈ s.tests, BankHit mode R p a.1 x y t ↔ want s.flip a.2 t = true

def advance (mode : Kind) (R p : Nat) (s : State) (i j : Int) (k : Nat) : State :=
  ⟨false,s.tests.map fun a => (nextBank mode R p a.1 i j k,want s.flip a.2 k)⟩

theorem advance_iff {R p : Nat} (pos : 0 < R) (hp : 0 < p) (mode : Kind) (s : State)
    {i j : Int} {k : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1)
    (k1 : k ≤ 1) (x y : Int) (t : Nat) :
    Matches mode R p (advance mode R p s i j k) x y t ↔
    Matches mode R p s (2*x+i) (2*y+j) (2*t+k) := by
  simp only [Matches,advance,List.forall_mem_map,nextBank_iff pos hp mode _ i0 i1 j0 j1 k1,want,
    Bool.false_and,Bool.xor_false,show (2*t+k)%2 = k%2 by omega]

def initial (R p n : Nat) (c : Config Bool) (h : Pattern) : State :=
  ⟨n == 63,h.map fun a =>
    (initialBank R p (fun x y => c (x+a.1) (y+a.2.1) == active n), a.2.2 == active n)⟩

theorem initial_iff {r p n : Nat} (hn : n ∈ rules) (hp : 0 < p) {c : Config Bool}
    (hc : Tame r p c) (h : Pattern) (x y : Int) (t : Nat) :
    Matches (kind n) (Affine.extentFor r h) p (initial (Affine.extentFor r h) p n c h) x y t ↔
    ∀ a ∈ h, iter (Rule.ofNat n).ca.step t c (x+a.1) (y+a.2.1) = a.2.2 := by
  simp only [Matches,initial,List.forall_mem_map]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have off := radius_spec (x := a.1) (y := a.2.1) (ps := offsets h)
    (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have tame : Tame (Affine.extentFor r h) p (fun x y => c (x+a.1) (y+a.2.1) == active n) := by
    intro X Z Y W hx hy
    exact congrArg (· == active n) (hc _ _ _ _
      (Affine.translate (d := a.1) hx (by unfold Affine.extentFor; omega))
      (Affine.translate (d := a.2.1) hy (by unfold Affine.extentFor; omega)))
  rw [initialBank_iff hp _ tame,colour hn]
  simp only [Hit,Int.add_right_comm x _ a.1,Int.add_right_comm y _ a.2.1]

def atZero (R p : Nat) (s : State) (x y : Int) :=
  s.tests.all fun a => unpack R p (a.1.getD 0 []) x y == a.2

theorem atZero_iff (mode : Kind) (R p : Nat) (s : State) (x y : Int) :
    atZero R p s x y = true ↔ Matches mode R p s x y 0 := by
  simp only [atZero,Matches,List.all_eq_true,beq_iff_eq,bank_zero,want,
    show decide (0%2 = 1) = false by decide,Bool.and_false,Bool.xor_false]
  exact forall_congr' (fun a => forall_congr' (fun _ => Bool.eq_iff_iff))

def Good (R p m : Nat) (s : State) : Prop :=
  s.tests.length = m ∧ ∀ a ∈ s.tests, a.1.length = 6 ∧ ∀ l ∈ a.1, l.length = cells R p

private theorem planes_good (R p : Nat) (f : Nat → Config Bool) :
    (planes R p f).length = 6 ∧ ∀ l ∈ planes R p f, l.length = cells R p := by
  simp [planes,Affine.pack_length]

theorem initial_good (R p n : Nat) (c : Config Bool) (h : Pattern) :
    Good R p h.length (initial R p n c h) := by
  simp only [Good,initial,List.length_map,true_and,List.forall_mem_map]
  exact fun a _ => planes_good ..

theorem advance_good {R p m : Nat} (mode : Kind) {s : State} (hs : Good R p m s)
    (i j : Int) (k : Nat) : Good R p m (advance mode R p s i j k) := by
  simp only [Good,advance,List.length_map,hs.1,true_and,List.forall_mem_map]
  exact fun a _ => planes_good ..

def stateBound (R p m : Nat) := 2 * ((2 ^ cells R p)^6 * 2)^m

theorem finite_states (R p m : Nat) :
    ∃ pool : List State, pool.length = stateBound R p m ∧ ∀ s, Good R p m s → s ∈ pool := by
  let bits := [false,true]
  let banks := Affine.words (Affine.words bits (cells R p)) 6
  let tests := Affine.pairs Prod.mk banks bits
  refine ⟨Affine.pairs State.mk bits (Affine.words tests m),?_,?_⟩
  · simp only [Affine.pairs_length,Affine.words_length,banks,tests,stateBound]
    rfl
  · rintro ⟨f,ts⟩ ⟨len,ok⟩
    apply Affine.mem_pairs State.mk (by cases f <;> decide)
    apply Affine.mem_words len
    rintro ⟨a,b⟩ ha
    obtain ⟨six,rows⟩ := ok _ ha
    apply Affine.mem_pairs Prod.mk _ (by cases b <;> decide)
    apply Affine.mem_words six
    intro l hl
    exact Affine.mem_words (rows _ hl) (fun u _ => by cases u <;> decide)

end CA.Walk
