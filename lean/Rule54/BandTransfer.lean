import BandOrbit
import QueueTransfer

/-! Fixed test and bounded disagreement for every added host. -/
namespace CA.Band
open Rule54 Rule54Lean Detector CA.Weak

def start (c : Code) (z : Instance) : Config Bool :=
  band c false (queueWords (input z.machine (z.state,z.tape))).read

def observer (c : Code) (hc : good c) : Test :=
  probes c.width (c.width*4)
    (by have := hc.1; omega) 0 c.inverted c.inverted

theorem bounded_change (c : Code) (z v : Instance) :
    ∃ R : Int, ∀ x y : Int, x / c.width ≤ 3 ∨ R ≤ x / c.width ∨
      y < (c.cut:Int)+1-c.height ∨ c.cut < y → start c z x y = start c v x y :=
  ⟨_,agrees 3 _ (queue_agrees _ _)⟩

theorem detects {c : Code} {n : Nat} (hc : good c) (hn : n ∈ c.hosts) (z : Instance) :
    z.halts ↔ (observer c hc).onGrid (Rule.ofNat n) (start c z) := by
  rw [← Test.hit_iff_grid,observer,probe_hit,start,queue_read]
  refine (rule54_fixed_grid z.machine (z.state,z.tape)).trans ?_
  have obs (t : Nat) (a : Row) (x : Int) (h : x%2=1) :
      iter (Rule.ofNat n).ca.step (c.width*4*t) (band c false a) (c.width*x) 0 =
        c.inverted ↔ steps (4*t) a x = false := by
    rw [Nat.mul_assoc,readout hc hn _ _ _ h,Detector.same]
    cases c.inverted <;> cases steps (4*t) a x <;> decide
  have p (i : Int) : point i % 2 = 1 := by unfold point; omega
  have q (i : Int) : (point i+644346) % 2 = 1 := by have := p i; omega
  have s (i : Int) : (point i+684330) % 2 = 1 := by have := p i; omega
  simp only [obs _ _ _ (p _),obs _ _ _ (q _),obs _ _ _ (s _)]
  simp only [Detector.three,compiled,same_cycle,Stations.bit,Layout.bit,point]

/-- The data for the encoder come from a fixed finite list. The same code
handles every input, with the complementary test on the exchanged host. -/
theorem extra (n : Nat) (hn : n ∈ casesList.flatMap Code.hosts) :
    ∃ c, ∃ hc : c ∈ casesList, n ∈ c.hosts ∧
      (∀ z : Instance, z.halts ↔ (observer c (all_cases c hc)).onGrid (Rule.ofNat n) (start c z)) ∧
      (∀ z : Instance, z.halts ↔ (observer c (all_cases c hc)).flip.onGrid
         (Rule.ofNat n).exch (neg (start c z))) ∧
      ∀ z v, ∃ B : Int, ∀ x y : Int, x < -B ∨ B < x ∨ y < -B ∨ B < y →
        start c z x y = start c v x y ∧ neg (start c z) x y = neg (start c v) x y := by
  obtain ⟨c,hc,hn⟩ := List.mem_flatMap.mp hn
  have g := all_cases c hc
  refine ⟨c,hc,hn,detects g hn,?_,?_⟩
  · intro z
    refine (detects g hn z).trans ?_
    have flip_iff (b d : Bool) : (!b) = (!d) ↔ b = d := by cases b <;> cases d <;> decide
    simp only [Test.onGrid, Test.flip, Rule.iter_exch, neg, flip_iff]
  intro z v
  obtain ⟨R,h⟩ := bounded_change c z v
  refine ⟨2*max R 0 + c.height, ?_⟩
  intro x y out
  have eq : start c z x y = start c v x y := by
    apply h
    have := g.2.2.1
    rcases g.1 with e | e <;> simp [e] <;> omega
  exact ⟨eq, congrArg Bool.not eq⟩

end CA.Band
