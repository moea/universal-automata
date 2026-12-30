import Reduction
import Pairs
import Universal.Plane

/-! The rule 54 branch of the lower bound, independently of Cook. -/
namespace CA.Weak
open Rule54 Rule54Lean Detector CA.Strip54
open Detector.Program (bank)

private theorem period (a : Nat → Bool) (p : Nat) (hp : 0 < p)
    (h : ∀ i, a (i+p) = a i) (i : Nat) : a (i%p) = a i := by
  by_cases lt : i < p
  · rw [Nat.mod_eq_of_lt lt]
  · rw [Nat.mod_eq_sub_mod (by omega),period a p hp h (i-p),←h (i-p),
        Nat.sub_add_cancel (by omega)]
termination_by i
decreasing_by omega

private theorem recover (a : Int → Bool) (p q : Int) (m : Nat)
    (l : LeftPeriodic a 3 p) (r : RightPeriodic a (4+m) q) :
    Words.read ⟨p.toNat-1,m,q.toNat-1,fun j => a (3-j.val),fun j => a (4+j.val),
      fun j => a (4+(m:Int)+j.val)⟩ = a := by
  funext x
  have hp := l.1
  have hq := r.1
  simp only [Words.read]
  split
  · change a (3-↑((3-x).toNat % (p.toNat-1+1))) = _
    rw [show p.toNat-1+1 = p.toNat by omega]
    have e := period (fun j => a (3-j)) p.toNat (by omega) (by
      intro i
      dsimp only
      rw [show 3-((↑(i+p.toNat)):Int) = 3-i-p by omega]
      exact l.2 _ (by omega)) (3-x).toNat
    simpa only [show 3-((3-x).toNat:Int) = x by omega] using e
  · split
    · change a (4+((x-4).toNat:Int)) = a x
      congr 1
      omega
    · rename_i hx hm
      change ¬ (x-4).toNat < m at hm
      change a (4+(m:Int)+↑(((x-4).toNat-m) % (q.toNat-1+1))) = _
      rw [show q.toNat-1+1 = q.toNat by omega]
      have e := period (fun j => a (4+(m:Int)+j)) q.toNat (by omega) (by
        intro i
        dsimp only
        rw [show 4+(m:Int)+((↑(i+q.toNat)):Int) = 4+m+i+q by omega]
        exact r.2 _ (by omega)) ((x-4).toNat-m)
      simpa only [show 4+(m:Int)+(((x-4).toNat-m:Nat):Int) = x by omega] using e

theorem queue_read (u : List Bool) : (queueWords u).read = Layout.bit bank.cycle u := by
  obtain ⟨l,r⟩ := bank.tails u
  apply recover _ _ _ _ l
  rw [show 4+((4*(((u.length:Int)+1)*Layout.P)-4).toNat:Int) =
      4*(((u.length:Int)+1)*Layout.P) by unfold Layout.P; omega]
  exact r

/-- All compiled rows agree off a finite interval. Equal periods alone
would not suffice. Both seeds use the same reference words and phases. -/
theorem queue_agrees (u v : List Bool) (x : Int)
    (outside : x ≤ 3 ∨ max (rightEnd u) (rightEnd v) ≤ x) :
    (queueWords u).read x = (queueWords v).read x := by
  rw [queue_read, queue_read]
  unfold Layout.bit ungroup
  rcases outside with left | right
  · rw [Layout.left_agrees _ u _ (by omega), Layout.left_agrees _ v _ (by omega)]
  · unfold rightEnd at right
    rw [Layout.right_agrees _ u _ (by omega), Layout.right_agrees _ v _ (by omega)]

theorem of_queue {r : Rule} (s : Stamp) (a : Test)
    (h : ∀ z : Instance, z.halts ↔
      a.hit r (s.paint (Layout.bit bank.cycle (input z.machine (z.state,z.tape))))) :
    Universal r := by
  refine ⟨.queue,s,a,fun z => ⟨⟨0,_,rfl⟩,?_⟩⟩
  intro t w e
  cases Option.some.inj e
  rw [queue_read]
  exact (h z).trans (a.hit_iff_grid _ _)

/-- The three entries of the test refer to distinct horizontal positions. -/
def Test.Three (a : Test) : Prop :=
  a.n = 3 ∧ ∀ i j, a.offset i = a.offset j → i = j

/-- A single three-cell test and stamp work for every input to the
explicit Rule 54 queue compiler, with no external compiler hypothesis. -/
def ThreeGrid (r : Rule) : Prop :=
  ∃ (s : Stamp) (a : Test), a.Three ∧ ∀ z : Instance, z.halts ↔
    a.onGrid r (s.paint (queueWords (input z.machine (z.state,z.tape))).read)

theorem ThreeGrid.exchange {r : Rule} (h : ThreeGrid r) : ThreeGrid r.exch := by
  obtain ⟨s,a,three,test⟩ := h
  refine ⟨s.flip,a.flip,three,fun z => (test z).trans ?_⟩
  rw [← Test.hit_iff_grid,← Test.hit_iff_grid]
  exact a.exchange r s _

theorem ThreeGrid.universal {r : Rule} (h : ThreeGrid r) : Universal r := by
  obtain ⟨s,a,_,test⟩ := h
  refine ⟨.queue,s,a,fun z => ⟨⟨0,_,rfl⟩,?_⟩⟩
  intro t w e
  cases Option.some.inj e
  exact test z

theorem three_of_queue {r : Rule} (s : Stamp) (a : Test) (three : a.Three)
    (h : ∀ z : Instance, z.halts ↔
      a.hit r (s.paint (Layout.bit bank.cycle (input z.machine (z.state,z.tape))))) :
    ThreeGrid r := by
  refine ⟨s,a,three,fun z => ?_⟩
  rw [queue_read]
  exact (h z).trans (a.hit_iff_grid _ _)

/-- A three-cell reduction using the specified row encoding, including its
finite description. The full-row decoder can use this very same map. -/
def QueueRealizes (r : Rule) (E : (Int → Bool) → Config Bool) : Prop :=
  ∃ (s : Stamp) (a : Test), (∀ row, s.paint row = E row) ∧ a.Three ∧
    ∀ z : Instance, z.halts ↔ a.hit r (E (Layout.bit bank.cycle (input z.machine (z.state,z.tape))))

theorem QueueRealizes.exchange {r : Rule} {E : (Int → Bool) → Config Bool}
    (h : QueueRealizes r E) : QueueRealizes r.exch (fun row => neg (E row)) := by
  obtain ⟨s,a,layout,three,test⟩ := h
  refine ⟨s.flip,a.flip,fun row => congrArg neg (layout row),three,?_⟩
  intro z
  refine (test z).trans ?_
  simp only [←layout]
  exact a.exchange r s _

theorem QueueRealizes.threeGrid {r : Rule} {E : (Int → Bool) → Config Bool}
    (h : QueueRealizes r E) : ThreeGrid r := by
  obtain ⟨s,a,layout,three,test⟩ := h
  apply three_of_queue s a three
  intro z
  rw [layout]
  exact test z

theorem QueueRealizes.universal {r : Rule} {E : (Int → Bool) → Config Bool}
    (h : QueueRealizes r E) : Universal r :=
  h.threeGrid.universal

def point (i : Int) := 4 * origin (bank.slot i) + 3
def stride := 4 * (bank.offset 396 * Layout.P)
def gap (j : Fin 3) : Int := if j.val = 0 then 0 else if j.val = 1 then 644346 else 684330

theorem gap_injective (m : Int) (hm : m ≠ 0) :
    ∀ i j : Fin 3, m * gap i = m * gap j → i = j := by
  have inj : ∀ i j : Fin 3, gap i = gap j → i = j := by decide
  exact fun i j e => inj i j (Int.eq_of_mul_eq_mul_left hm e)

/-- The two secondary probes may require a different colour from the first. -/
def probes (m : Int) (g : Nat) (hg : 0 < g) (y : Int) (b c : Bool) : Test :=
  ⟨m*point 0,y,-(m*stride),0,0,g,0,hg,3,fun j => m*gap j,fun j => if j.val = 0 then b else c⟩

theorem three_probes (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩, ?_⟩
  rintro ⟨a,b,c⟩ i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> assumption

theorem probe_hit (m : Int) (g : Nat) (hg : 0 < g) (y : Int) (b d : Bool)
    (r : Rule) (c : CA.Config Bool) :
    (probes m g hg y b d).hit r c ↔ ∃ (t : Nat) (j : Int),
      let row := fun x => iter r.ca.step (g*t) c (m*x) y
      row (point j) = b ∧ row (point j+644346) = d ∧ row (point j+684330) = d := by
  have addr (j : Int) (k : Fin 3) :
      m*point 0 + -(m*stride)*j + m*gap k = m*(point j+gap k) := by
    have e : point j = point 0 - j*stride := grid_affine j
    rw [e,Int.mul_add m (_ - _) _,Int.mul_sub,Int.neg_mul,
        Int.mul_comm j stride,← Int.mul_assoc,Int.sub_eq_add_neg]
  simp only [Test.hit,probes,Nat.add_zero,Int.zero_mul,Int.add_zero,addr]
  simp only [three_probes, show gap 0 = 0 from rfl, Int.add_zero]
  rfl

private theorem single (r : Rule) (c : CA.Config Bool) :
    reaches r c false ↔ (probes 1 4 (by decide) 0 false false).hit r c := by
  rw [probe_hit]
  simp only [reaches,point,Int.one_mul]

/-- Every unit-width code has the same sample and the same global test. -/
private theorem unit_columns (r : Rule) (s : Stamp)
    (h : ∀ row t x, iter r.ca.step (4*t) (s.paint row) x 0 = steps (4*t) row x) :
    Universal r := by
  apply of_queue s (probes 1 4 (by decide) 0 false false)
  intro z
  rw [← single]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  simp only [reaches,Detector.three,h,compiled,same_cycle,Stations.bit,Layout.bit]

private def band (r : Nat) : Stamp :=
  ⟨1,4,by decide,by decide,false,.strip,1,by decide,fun _ b _ _ _ y => col r b y⟩

private theorem paint_band (r : Nat) (a : Row) : (band r).paint a = encode r a := by
  funext x y
  simp only [Stamp.paint,band,level,Int.ediv_one,Bool.false_eq_true,ite_false,encode]
  split
  · rfl
  · change col r (a x) 8 = col r (a x) y
    rw [outside _ _ 8 (by decide),outside _ _ y (by omega)]

theorem strip (r : Nat) (hr : r ∈ rules) : Universal (Rule.ofNat r) := by
  apply unit_columns _ (band r)
  intro a t x
  rw [paint_band,readout r hr,same]

/-- The very same finite strip works on an alternating uniform exterior. -/
theorem strip931 : Universal (Rule.ofNat 931) := by
  apply unit_columns _ (band 3164)
  intro a t x
  rw [paint_band,show 4*t = 2*(2*t) by omega,even_931,readout 3164 (by decide),same]

theorem strip3156_universal : Universal (Rule.ofNat 3156) := by
  let s : Stamp := ⟨1,4,by decide,by decide,false,.strip,1,by decide,fun l a b _ _ y => bar l a b y⟩
  apply unit_columns _ s
  intro a t x
  have e : s.paint a = strip3156 a := by
    funext i y
    simp only [Stamp.paint,s,level,Int.ediv_one,Bool.false_eq_true,ite_false,strip3156]
    split
    · rfl
    · change bar _ _ _ 8 = bar _ _ _ y
      rw [off_bar _ _ _ 8 (by decide),off_bar _ _ _ y (by omega)]
  have sim := iter_scaled (F := (Rule.ofNat 3156).ca.step) (g := 1)
    (E := strip3156) (f := step54) step3156 (4*t) a
  rw [Nat.one_mul] at sim
  rw [e,sim,same]
  rfl

theorem pair_realizes (a : Nat × Pairs.Tile) (ha : a ∈ Pairs.cert) :
    QueueRealizes (Rule.ofNat a.1) (Pairs.layout a.2) := by
  have hp : 0 < (a.2.h : Int) := by exact_mod_cast (Pairs.valid a ha).1
  let s : Stamp := ⟨2,a.2.h,by decide,hp,false,.repeatAll,1,by decide,
    fun _ b _ _ x y => Pairs.pix a.2 b (decide (x.val=1)) y⟩
  have e (row : Int → Bool) : s.paint row = Pairs.layout a.2 row := by
    funext x y
    simp only [Stamp.paint,s,level,residue,Bool.false_eq_true,ite_false,
      Pairs.layout,Pairs.pix,Int.emod_emod]
  refine ⟨s, probes 2 8 (by decide) 0 true true, e, ⟨rfl,gap_injective 2 (by decide)⟩, ?_⟩
  intro z
  rw [probe_hit]
  exact (Pairs.additional a ha z.machine (z.state,z.tape)).2

theorem pairs (a : Nat × Pairs.Tile) (ha : a ∈ Pairs.cert) : Universal (Rule.ofNat a.1) :=
  (pair_realizes a ha).universal

/-- Code a binary symbol for an intrinsic simulation. -/
def bit (b : Bool) : Fin 2 := if b then 1 else 0

def rows (a : Int → Bool) : Config (Fin 2) := fun x _ => bit (a x)

/-- The target for the thirteen universal classes runs Rule 54 independently on each row. -/
def horizontal54 : Automaton (Fin 2) :=
  VN fun o w e _ _ => bit (local54 (w.val == 1) (o.val == 1) (e.val == 1))

theorem horizontal54_step (a : Int → Bool) :
    horizontal54.step (rows a) = rows (step54 a) := by
  funext x y
  unfold horizontal54
  rw [VN_step]
  simp only [rows,step54]
  cases a (x-1) <;> cases a x <;> cases a (x+1) <;> rfl

/-- Observe the colour of zero at a pixel distinguishing the two blocks.
Testing that pixel at all three offsets of Theorem E avoids any use of Cook. -/
theorem intrinsic54_three {r : Rule} (h : IntrinsicallyUniversal r.ca) : ThreeGrid r := by
  obtain ⟨w,g,f,hw,hg,inj,step⟩ := h 2 horizontal54
  have pixel : ∃ x y, 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < w ∧ f (bit false) x y ≠ f (bit true) x y := by
    apply Classical.byContradiction
    intro bad
    apply (show bit false ≠ bit true by decide)
    apply inj
    intro x y hx hX hy hY
    exact Classical.byContradiction fun ne => bad ⟨x,y,hx,hX,hy,hY,ne⟩
  obtain ⟨x,y,hx,hX,hy,hY,diff⟩ := pixel
  let u : Stamp := ⟨w,w,hw,hw,false,.repeatAll,1,by decide,fun _ b _ _ i j => f (bit b) i j⟩
  let a : Test := ⟨x+w*point 0,y,-(w*stride),0,0,g*4,0,by omega,3,
    fun j => w*gap j,fun _ => f (bit false) x y⟩
  have sim (k : Nat) (row : Int → Bool) :
      iter r.ca.step (g*k) (u.paint row) = u.paint (iter step54 k row) := by
    apply iter_scaled (E := u.paint)
    intro a
    change iter _ g (enc w f (rows a)) = _
    rw [step,horizontal54_step]
    rfl
  have obs (row : Int → Bool) (i : Int) :
      u.paint row (x+w*i) y = f (bit (row i)) x y := by
    simp only [Stamp.paint,u,level,residue,Bool.false_eq_true,ite_false,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw),Int.ediv_eq_zero_of_lt hx hX,
      Int.zero_add,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hx hX,Int.emod_eq_of_lt hy hY]
  have decode (b : Bool) : f (bit b) x y = f (bit false) x y ↔ b = false := by
    cases b <;> simp [Ne.symm diff]
  have addr (i : Int) (j : Fin 3) :
      x+w*point 0 + -(w*stride)*i + w*gap j = x+w*(point i + gap j) := by
    have e : point i = point 0 - i*stride := grid_affine i
    rw [e,Int.mul_add w (_ - _) _,Int.mul_sub,Int.neg_mul,Int.mul_comm i stride,
        ← Int.mul_assoc,Int.sub_eq_add_neg,Int.add_assoc x (w*point 0),Int.add_assoc]
  have hit (row : Int → Bool) :
      a.hit r (u.paint row) ↔ ∃ (t : Nat) (i : Int), three (steps (4*t) row) (point i) := by
    simp only [Test.hit,a,Nat.add_zero,Int.zero_mul,Int.add_zero,addr,
      Nat.mul_assoc g 4,sim,obs,decode,same]
    constructor
    · rintro ⟨t,i,p⟩
      exact ⟨t,i,by simpa only [show gap 0 = 0 from rfl,Int.add_zero] using p 0,p 1,p 2⟩
    · rintro ⟨t,i,p,q,s⟩
      refine ⟨t,i,fun j => ?_⟩
      have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases e with rfl|rfl|rfl
      · simpa only [show gap 0 = 0 from rfl,Int.add_zero] using p
      · exact q
      · exact s
  apply three_of_queue u a ⟨rfl,gap_injective w (by omega)⟩
  intro z
  rw [hit]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  simp only [compiled,same_cycle,Stations.bit,Layout.bit,point]

theorem intrinsic54 {r : Rule} (h : IntrinsicallyUniversal r.ca) : Universal r :=
  (intrinsic54_three h).universal

end CA.Weak
