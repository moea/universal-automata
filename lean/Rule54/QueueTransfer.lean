import Reduction
import Pairs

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

private theorem of_queue {r : Rule} (s : Stamp) (a : Test)
    (h : ∀ z : Instance, z.halts ↔
      a.hit r (s.paint (Layout.bit bank.cycle (input z.machine (z.state,z.tape))))) :
    Universal r := by
  refine ⟨.queue,s,a,fun z => ⟨⟨0,_,rfl⟩,?_⟩⟩
  intro t w e
  cases Option.some.inj e
  rw [queue_read]
  exact (h z).trans (a.hit_iff_grid _ _)

def point (i : Int) := 4 * origin (bank.slot i) + 3
def stride := 4 * (bank.offset 396 * Layout.P)
def gap (j : Fin 3) : Int := if j.val = 0 then 0 else if j.val = 1 then 33554430 else 33594414

def probes (m : Int) (g : Nat) (hg : 0 < g) (b : Bool) : Test :=
  ⟨m*point 0,0,-(m*stride),0,0,g,0,hg,3,fun j => m*gap j,fun _ => b⟩

private theorem probe_hit (m : Int) (g : Nat) (hg : 0 < g) (b : Bool) (r : Rule) (c : CA.Config Bool) :
    (probes m g hg b).hit r c ↔ ∃ (t : Nat) (j : Int),
      let row := fun x => iter r.ca.step (g*t) c (m*x) 0
      row (point j) = b ∧ row (point j+33554430) = b ∧ row (point j+33594414) = b := by
  have addr (j : Int) (k : Fin 3) :
      m*point 0 + -(m*stride)*j + m*gap k = m*(point j+gap k) := by
    have e : point j = point 0 - j*stride := grid_affine j
    rw [e,Int.mul_add m (_ - _) _,Int.mul_sub,Int.neg_mul,
        Int.mul_comm j stride,← Int.mul_assoc,Int.sub_eq_add_neg]
  simp only [Test.hit,probes,Nat.add_zero,Int.zero_mul,Int.add_zero,addr]
  constructor
  · rintro ⟨t,i,h⟩
    exact ⟨t,i,by simpa only [show gap 0 = 0 from rfl,Int.add_zero] using h 0,h 1,h 2⟩
  · rintro ⟨t,i,h0,h1,h2⟩
    refine ⟨t,i,?_⟩
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl|rfl|rfl
    · rw [show gap 0 = 0 from rfl,Int.add_zero]
      exact h0
    · exact h1
    · exact h2

private theorem single (r : Rule) (c : CA.Config Bool) :
    reaches r c false ↔ (probes 1 4 (by decide) false).hit r c := by
  rw [probe_hit]
  simp only [reaches,point,Int.one_mul]

theorem strip (r : Nat) (hr : r ∈ rules) : Universal (Rule.ofNat r) := by
  let s : Stamp := ⟨1,4,by decide,by decide,false,.strip,fun b _ y => col r b y⟩
  apply of_queue s (probes 1 4 (by decide) false)
  intro z
  have e (a : Int → Bool) : s.paint a = encode r a := by
    funext x y
    simp only [Stamp.paint,s,level,Int.ediv_one,Bool.false_eq_true,ite_false,encode]
    split
    · rfl
    · change col r (a x) 8 = col r (a x) y
      rw [outside _ _ 8 (by decide),outside _ _ y (by omega)]
  rw [e,←single]
  exact (nine_weak r hr z.machine (z.state,z.tape)).2

theorem columns (a : Nat × Periodic.Tile) (ha : a ∈ Periodic.cert) : Universal (Rule.ofNat a.1) := by
  have hp : 0 < (a.2.h : Int) := by exact_mod_cast (Periodic.valid a ha).1
  let s : Stamp := ⟨1,a.2.h,by decide,hp,false,.repeatAll,
    fun b _ y => Periodic.pixel a.2 false b y⟩
  apply of_queue s (probes 1 4 (by decide) false)
  intro z
  have e (row : Int → Bool) : s.paint row = Periodic.layout a.2 false row := by
    funext x y
    simp only [Stamp.paint,s,level,residue,Int.ediv_one,Bool.false_eq_true,ite_false,
      Periodic.layout,Periodic.pixel,Int.emod_emod]
  rw [e,←single]
  exact (Periodic.additional a ha z.machine (z.state,z.tape)).2

theorem pairs (a : Nat × Pairs.Tile) (ha : a ∈ Pairs.cert) : Universal (Rule.ofNat a.1) := by
  have hp : 0 < (a.2.h : Int) := by exact_mod_cast (Pairs.valid a ha).1
  let s : Stamp := ⟨2,a.2.h,by decide,hp,false,.repeatAll,
    fun b x y => Pairs.pix a.2 b (decide (x.val=1)) y⟩
  apply of_queue s (probes 2 8 (by decide) true)
  intro z
  have e (row : Int → Bool) : s.paint row = Pairs.layout a.2 row := by
    funext x y
    simp only [Stamp.paint,s,level,residue,Bool.false_eq_true,ite_false,
      Pairs.layout,Pairs.pix,Int.emod_emod]
  rw [e,probe_hit]
  exact (Pairs.additional a ha z.machine (z.state,z.tape)).2

end CA.Weak
