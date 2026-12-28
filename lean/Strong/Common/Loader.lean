import Timed

/-! A finite input on each incoming half-line. The k-th H reaches its
jack at global diagonal time 16+kQ. At that cut ownership transfers to
the next wire. The loader has no further input. -/
namespace CA.Loader
open Gate Gate.Assembly
open Fabric (Q)
set_option maxHeartbeats 1800000

structure Train where
  size : Nat
  bits : Nat → Bool
  finite : ∀ q, size ≤ q → bits q = false

def jack (p : Point) : CA.Wire.Jack := ⟨p,.Y,false⟩

def due (q : Nat) := 16+q*Q

def launch (p : Point) (q t : Nat) := alongLine p .Y ((t:Int)-due q)

def shot (p : Point) (bs : Train) (q t : Nat) :=
  draw (packet (launch p q t) .Y (bs.bits q))

def waiting (p : Point) (bs : Train) (t q : Nat) :=
  if t<due q then shot p bs q t else empty

def delivered (p : Point) (bs : Train) (t q : Nat) :=
  if t=due q then draw (packet p .Y (bs.bits q)) else empty

def body (p : Point) (bs : Train) (t : Nat) :=
  cover ((List.range bs.size).map (waiting p bs t))

theorem shot_step (r : Nat) (hr : r ∈ [453,461]) (p : Point) (bs : Train) (q t : Nat) :
    run r 2 (shot p bs q t) = shot p bs q (t+1) := by
  unfold shot launch
  rw [packet_step r hr,along_add,show (t:Int)-due q+1 = (↑(t+1 : Nat) : Int)-due q by omega]

theorem packet_step' (r : Nat) (hr : r ∈ [453,461]) (p : Point) (bs : Train)
    (t q : Nat) : run r 2 (waiting p bs t q) =
      join (waiting p bs (t+1) q) (delivered p bs (t+1) q) := by
  rcases Nat.lt_trichotomy (t+1) (due q) with before|arrival|past
  · simp only [waiting,delivered,before,show t < due q by omega,show t+1≠due q by omega,
      ite_true,ite_false,shot_step _ hr]
    funext x y; simp [join,empty]
  · simp only [waiting,delivered,show t < due q by omega,arrival,
      ite_true,shot_step _ hr]
    simp only [Nat.lt_irrefl,ite_false]
    funext x y; simp [shot,join,empty,launch]
  · simp only [waiting,delivered,show ¬t < due q by omega,show ¬t+1<due q by omega,
      show t+1≠due q by omega,ite_false,diagonal_blank _ hr]
    rfl

theorem flight_bounds (p : Point) (bs : Train) (t q : Nat) (x y : Int)
    (h : waiting p bs t q x y = true) :
    t < due q ∧ p.1+p.2-1 ≤ x+y ∧ x+y ≤ p.1+p.2+1 ∧
    p.1-p.2+2*((t:Int)-due q)+1 ≤ x-y ∧ x-y ≤ p.1-p.2+2*((t:Int)-due q)+7 := by
  unfold waiting at h
  split at h
  · rename_i before
    have mem : (x,y) ∈ packet (launch p q t) .Y (bs.bits q) := of_decide_eq_true h
    cases bit : bs.bits q with
    | false => simp [packet,onBit,bit] at mem
    | true =>
      simp only [bit,packet,onBit,ite_true,pose,List.mem_map] at mem
      obtain ⟨a,ha,eq⟩ := mem
      have b : ∀ z ∈ H, -1 ≤ z.1-z.2 ∧ z.1-z.2 ≤ 1 ∧ 1 ≤ z.1+z.2 ∧ z.1+z.2 ≤ 7 := by decide
      have g := b a ha
      simp only [launch,alongLine,Frame.act,Prod.mk.injEq] at eq
      omega
  · contradiction

theorem distinct (p : Point) (bs : Train) (t : Nat) :
    ((List.range bs.size).map (waiting p bs t)).Pairwise (SeparateAt 4) := by
  rw [List.pairwise_map]
  have h : (List.range bs.size).Nodup := List.nodup_range
  apply h.imp
  intro q u ne x y a i j b close
  have s := flight_bounds _ _ _ _ _ _ a
  have f := flight_bounds _ _ _ _ _ _ b
  simp only [Close] at close
  unfold due Q at s f
  omega

theorem received (p : Point) (bs : Train) (t : Nat) :
    cover ((List.range bs.size).map (delivered p bs t)) = Fabric.pin (jack p) 16 bs.bits t := by
  by_cases hit : ∃ q < bs.size, t=due q
  · obtain ⟨q,hq,eq⟩ := hit
    have e : Fabric.pin (jack p) 16 bs.bits t = draw (packet p .Y (bs.bits q)) := by
      rw [eq,due,Fabric.at_edge]
      simp [jack,CA.Wire.Jack.showAt,packet]
    rw [e]
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [Fabric.components]
    constructor
    · rintro ⟨j,hj,live⟩
      unfold delivered at live
      split at live
      · rename_i eq'
        have same : j=q := by unfold due Q at eq eq'; omega
        subst j
        exact live
      · exact False.elim (Bool.false_ne_true live)
    · intro h
      exact ⟨q,List.mem_range.mpr hq,by simp only [delivered,eq,ite_true]; exact h⟩
  · have off : Fabric.pin (jack p) 16 bs.bits t = empty :=
      Fabric.pin_unique _ _ _ _ (by
        intro j
        by_cases small : j<bs.size
        · exact .inl (fun h => hit ⟨j,small,h⟩)
        exact .inr (bs.finite j (by omega)))
    rw [off]
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [Fabric.components]
    constructor
    · rintro ⟨j,hj,live⟩
      have ne : t ≠ due j := fun h => hit ⟨j,List.mem_range.mp hj,h⟩
      simpa only [delivered,ne,ite_false] using live
    · intro h; contradiction

theorem step (r : Nat) (hr : r ∈ [453,461]) (p : Point) (bs : Train) (t : Nat) :
    run r 2 (join (body p bs t) empty) =
      join (body p bs (t+1)) (Fabric.pin (jack p) 16 bs.bits (t+1)) := by
  have e : join (body p bs t) empty = body p bs t := by funext x y; simp [join,empty]
  rw [e,←received,body,body,
    many 2 _ (light2 r) (diagonal_blank _ hr) _ (distinct _ _ _),List.map_map]
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Fabric.components,Function.comp_def,packet_step' _ hr,join,Bool.or_eq_true,
    and_or_left,exists_or]

theorem finite (p : Point) (bs : Train) : Bounded (join (body p bs 0) empty) := by
  have e : join (body p bs 0) empty = body p bs 0 := by funext x y; simp [join,empty]
  rw [e]
  apply bounded_cover
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  simp only [waiting,show 0 < due q by unfold due; omega,ite_true]
  exact drawn _

def source (r : Nat) (hr : r ∈ [453,461]) (p : Point) (bs : Train) : Fabric.Part r where
  body := body p bs
  receive := fun _ => empty
  emit := Fabric.pin (jack p) 16 bs.bits
  finite := finite p bs
  step := step r hr p bs

theorem front (r : Nat) (hr : r ∈ [453,461]) (p : Point) (bs : Train) (t : Nat) :
    Fabric.front (source r hr p bs) t = body p bs t := by
  funext x y; simp [Fabric.front,source,join,empty]

#print axioms source

abbrev Index := Fin 10

/-- The ten columns correspond, in order, to first, head, init0 through
init3, loadV, loadE, loadL and loadR. Translation z is in physical cells. -/
def column (j : Index) : Int := (500+6*(j.val:Int))*2^132
def row : Int := -10030*2^132
def anchor (z : Point) (j : Index) : Point :=
  (z.1+column j+row+1,z.2+column j-row)

def lanes (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Index → Train) :=
  (List.finRange 10).map fun j => source r hr (anchor z j) (bs j)

theorem extent (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Train)
    (j : Index) (t : Nat) (x y : Int)
    (h : Fabric.front (source r hr (anchor z j) bs) t x y = true) :
    z.1+z.2+2*column j ≤ x+y ∧ x+y ≤ z.1+z.2+2*column j+2 ∧
      x-y ≤ z.1-z.2+2*row+6 := by
  rw [front,body,Fabric.components] at h
  obtain ⟨q,hq,live⟩ := h
  have b := flight_bounds _ _ _ _ _ _ live
  simp only [anchor] at b
  omega

theorem separated (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Index → Train) :
    (lanes r hr z bs).Pairwise Fabric.Apart := by
  rw [lanes,List.pairwise_map]
  have nodup : (List.finRange 10).Nodup := by decide +kernel
  apply nodup.imp
  intro i j ne t x y a u v b close
  have e := extent _ _ _ _ _ _ _ _ a
  have f := extent _ _ _ _ _ _ _ _ b
  simp only [Close,column] at e f close
  omega

/-- A finite loader pulse train. T is the selected power of four. The
width is one or more stack-bit pairs. Both the columns and the boot
offset are independent of T and the encoded words. -/
structure Word where
  T : Nat
  width : Nat
  nonempty : 0 < width
  state : Nat
  scan : Bool
  left : Nat
  right : Nat

def Word.letter (w : Word) (i : Nat) : Index → Bool
  | 0 => decide (i=0)
  | 1 => decide (i=0) && w.scan
  | 2 => decide (i=0) && w.state.testBit 0
  | 3 => decide (i=0) && w.state.testBit 1
  | 4 => decide (i=0) && w.state.testBit 2
  | 5 => decide (i=0) && w.state.testBit 3
  | 6 => true
  | 7 => decide (i+1=w.width)
  | 8 => w.left.testBit i
  | _ => w.right.testBit i

def Word.bit (w : Word) (j : Index) (q : Nat) :=
  decide (w.T ≤ q ∧ q < w.T+3*w.width ∧ (q-w.T)%3=0) && w.letter ((q-w.T)/3) j

def Word.train (w : Word) (j : Index) : Train where
  size := w.T+3*w.width
  bits := w.bit j
  finite := by
    intro q h
    rw [bit,decide_eq_false (by omega),Bool.false_and]

theorem Word.when_on (w : Word) (j : Index) (q : Nat) :
    w.bit j q = true ↔ ∃ i < w.width, q=w.T+3*i ∧ w.letter i j=true := by
  rw [bit,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,a⟩
    exact ⟨(q-w.T)/3,by omega,by omega,a⟩
  rintro ⟨i,hi,eq,h⟩
  rw [show (q-w.T)/3=i by omega]
  exact ⟨by omega,h⟩

/-- The exact support of the loader at time zero. The initial
H anchors have displacement −16−(T+3i)Q from their wire jacks. -/
theorem seed (r : Nat) (hr : r ∈ [453,461]) (z : Point) (w : Word) (x y : Int) :
    Fabric.layer (lanes r hr z w.train) 0 x y = true ↔
      ∃ j : Index, ∃ i < w.width, w.letter i j=true ∧
        (x,y) ∈ pose (alongLine (anchor z j) .Y (-16-((w.T+3*i : Nat):Int)*Q)) .Y H := by
  rw [Fabric.layer,Fabric.components]
  have here (p : Point) (q : Nat) : launch p q 0 = alongLine p .Y (-16-(q:Int)*Q) := by
    unfold launch due
    simp only [Int.natCast_add,Int.natCast_mul]
    congr 1
    omega
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    rw [front,body,Fabric.components] at h
    obtain ⟨q,hq,live⟩ := h
    simp only [waiting,show 0 < due q by unfold due; omega,ite_true,shot,here,draw,
      packet,onBit,Word.train,decide_eq_true_eq] at live
    split at live
    · rename_i bit
      obtain ⟨i,hi,rfl,lit⟩ := (w.when_on j q).mp bit
      exact ⟨j,i,hi,lit,live⟩
    simp at live
  · rintro ⟨j,i,hi,lit,on⟩
    have inside : ∀ j : Index, j ∈ List.finRange 10 := by decide +kernel
    refine ⟨source r hr (anchor z j) (w.train j),List.mem_map.mpr ⟨j,inside _,rfl⟩,?_⟩
    rw [front,body,Fabric.components]
    refine ⟨w.T+3*i,List.mem_range.mpr (by simp only [Word.train]; omega),?_⟩
    have bit := (w.when_on j (w.T+3*i)).mpr ⟨i,hi,rfl,lit⟩
    simpa only [waiting,show 0 < due (w.T+3*i) by unfold due; omega,ite_true,shot,here,draw,
      packet,onBit,Word.train,bit,decide_eq_true_eq] using on

theorem output (r : Nat) (hr : r ∈ [453,461]) (z : Point) (w : Word) (j : Index) :
    (source r hr (anchor z j) (w.train j)).emit =
      Fabric.pin (jack (anchor z j)) 16 (w.bit j) := rfl

#print axioms seed
#print axioms separated
#print axioms output
end CA.Loader
