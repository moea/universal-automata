/-
Theorem A: thirteen rules with two states and four neighbours are intrinsically universal (Definition 1).
Each rule simulates the street automaton U (Universal/Tiles), U simulates the street automaton with crossings (Universal/Crossing), and that one simulates every cellular automaton of the plane (Universal/Macro, Plane, Radius).
-/
import Theorem252
import Theorem453
import Theorem461
import Universal.Catalogue
import Universal.Crossing
import Universal.Rules
import Universal.Tiles.T3312
import Universal.Tiles.T3320
import Universal.Tiles.T3728
import Universal.Tiles.T3736
import Universal.Tiles.T3760
import Universal.Tiles.T3768
import Universal.Tiles.T3792
import Universal.Tiles.T3800
import Universal.Tiles.T3824
import Universal.Tiles.T3832
namespace CA

/-- Three particle constructions followed by the ten wire constructions. -/
def allIntrinsic : List Nat := 252 :: 453 :: 461 :: rulesA

/-- The complete tile data agree within each of the two shared designs.
The local runs are certified separately under each host rule. -/
theorem shared_tiles :
    T3832.tiles = T3824.tiles ∧ T3760.tiles = T3824.tiles ∧
    T3768.tiles = T3824.tiles ∧ T3320.tiles = T3312.tiles :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Extend the wire check `exchange_numbers` to the full list. Each class
contributes two distinct rule numbers, with no overlap between classes. -/
theorem table_A :
    let exchanged := allIntrinsic.map (fun n => (Rule.ofNat n).exch.number)
    let numbered := allIntrinsic ++ exchanged
    exchanged = [3087, 1739, 1227, 3852, 3340, 3940, 3428, 3876, 3364, 3908, 3396, 3844, 3332] ∧
    allIntrinsic.length = 13 ∧ numbered.length = 26 ∧ numbered.Nodup := by decide

/-- Section 7, including the grouping factor of two in Banks' rule. -/
theorem banks_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Rule.ofNat 3824).ca.step (VN f).step 89700 365400 :=
  T3824.runs_U.trans (planar_binary_exact f)

theorem Runs.exch {S : Type} {r : Rule} {B : Config S → Config S} {w : Int} {g : Nat}
    (h : Runs r.ca.step B w g) : Runs r.exch.ca.step B w g := by
  obtain ⟨φ, hw, hg, inj, sim⟩ := h
  refine ⟨fun t i j => !φ t i j, hw, hg, ?_, ?_⟩
  · intro s t h; apply inj; intro i j a b c d
    simpa using h i j a b c d
  · intro c
    change iter _ _ (neg (enc w φ c)) = neg (enc w φ (B c))
    rw [r.iter_exch, sim]

/-- A row of the physical cost table, with side and time per primitive tile. -/
structure HostCost where
  rule : Nat
  exchange : Nat
  width : Int
  ticks : Nat
  deriving DecidableEq

def hostCosts : List HostCost :=
  [⟨252,3087,640,1860⟩, ⟨453,1739,280,1128⟩, ⟨461,1227,176,868⟩,
   ⟨3312,3852,96,121⟩, ⟨3320,3340,96,121⟩, ⟨3728,3940,71,101⟩,
   ⟨3736,3428,89,130⟩, ⟨3760,3876,69,87⟩, ⟨3768,3364,69,87⟩,
   ⟨3792,3908,64,80⟩, ⟨3800,3396,64,80⟩, ⟨3824,3844,69,87⟩, ⟨3832,3332,69,87⟩]

theorem hostCosts_distinct :
    hostCosts.map HostCost.rule = allIntrinsic ∧
    (hostCosts.flatMap fun d => [d.rule,d.exchange]).Nodup := by decide

/-- Each physical witness proves its own exchange, width and running time.
The lookup in `rows_valid` matches these records independently of list order. -/
def HostCost.Valid (d : HostCost) : Prop :=
  (Rule.ofNat d.rule).exch = Rule.ofNat d.exchange ∧
  Runs (Rule.ofNat d.rule).ca.step (Street Planar.out).step (2*d.width) d.ticks

namespace HostCost

private theorem certify {r e : Nat} {w : Int} {g : Nat}
    (birth : ∀ k, (Rule.ofNat r).exch.born k = (Rule.ofNat e).born k)
    (survival : ∀ k, (Rule.ofNat r).exch.surv k = (Rule.ofNat e).surv k)
    (run : Runs (Rule.ofNat r).ca.step (Street Planar.out).step (2*w) g) :
    Valid ⟨r,e,w,g⟩ :=
  ⟨congr (congrArg Rule.mk (funext birth)) (funext survival), run⟩

theorem valid252 : Valid ⟨252,3087,640,1860⟩ :=
  certify (by decide) (by decide) R252Tiles.runs

theorem valid453 : Valid ⟨453,1739,280,1128⟩ :=
  certify (by decide) (by decide) R453.runs

theorem valid461 : Valid ⟨461,1227,176,868⟩ :=
  certify (by decide) (by decide) R461.runs

theorem valid3312 : Valid ⟨3312,3852,96,121⟩ :=
  certify (by decide) (by decide) T3312.runs_U

theorem valid3320 : Valid ⟨3320,3340,96,121⟩ :=
  certify (by decide) (by decide) T3320.runs_U

theorem valid3728 : Valid ⟨3728,3940,71,101⟩ :=
  certify (by decide) (by decide) T3728.runs_U

theorem valid3736 : Valid ⟨3736,3428,89,130⟩ :=
  certify (by decide) (by decide) T3736.runs_U

theorem valid3760 : Valid ⟨3760,3876,69,87⟩ :=
  certify (by decide) (by decide) T3760.runs_U

theorem valid3768 : Valid ⟨3768,3364,69,87⟩ :=
  certify (by decide) (by decide) T3768.runs_U

theorem valid3792 : Valid ⟨3792,3908,64,80⟩ :=
  certify (by decide) (by decide) T3792.runs_U

theorem valid3800 : Valid ⟨3800,3396,64,80⟩ :=
  certify (by decide) (by decide) T3800.runs_U

theorem valid3824 : Valid ⟨3824,3844,69,87⟩ :=
  certify (by decide) (by decide) T3824.runs_U

theorem valid3832 : Valid ⟨3832,3332,69,87⟩ :=
  certify (by decide) (by decide) T3832.runs_U

end HostCost

open HostCost in
theorem rows_valid : ∀ (d : HostCost), d ∈ hostCosts →
    (Rule.ofNat d.rule).exch = Rule.ofNat d.exchange ∧
    Runs (Rule.ofNat d.rule).ca.step (Street Planar.out).step (2*d.width) d.ticks := by
  change ∀ d ∈ hostCosts, d.Valid
  simp [hostCosts,
    valid252, valid453, valid461, valid3312, valid3320,
    valid3728, valid3736, valid3760, valid3768, valid3792,
    valid3800, valid3824, valid3832]

/-- **Theorem A**, for both numbered members of every row of the cost table. -/
theorem theorem_A_numbered : ∀ n ∈ hostCosts.flatMap (fun d => [d.rule, d.exchange]),
    IntrinsicallyUniversal (Rule.ofNat n).ca := by
  intro n hn
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp hn
  obtain ⟨exchanged, run⟩ := rows_valid d hd
  have universal := planar_universal.of_simulates run.sim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact universal
  · rw [← exchanged]
    exact universal.exch

/-- The same result indexed by the thirteen representatives used in the census. -/
theorem theorem_A_all : ∀ r ∈ allIntrinsic, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca := by
  intro r hr
  rw [← hostCosts_distinct.1, List.mem_map] at hr
  obtain ⟨d, hd, rfl⟩ := hr
  have h := theorem_A_numbered d.rule (List.mem_flatMap.mpr ⟨d, hd, by simp⟩)
  exact ⟨h, h.exch⟩

/-- Theorem A covers all thirteen classes. The earlier ten-class statement
is available as `theorem_A_wires`. Census clients can keep using `theorem_A_all`. -/
theorem theorem_A : ∀ r ∈ allIntrinsic, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca :=
  theorem_A_all

/-- The ten wire rules and their exchanges of live and dead. -/
theorem theorem_A_wires : ∀ r ∈ rulesA, IntrinsicallyUniversal (Rule.ofNat r).ca ∧
    IntrinsicallyUniversal (Rule.ofNat r).exch.ca :=
  fun r hr => theorem_A_all r (by simp [allIntrinsic, hr])

def waveSide (q : Nat) : Nat := 4 + 16*q + 8*q^3

theorem wave_dimensions (q : Nat) :
    waveSide q = 2 * half q ∧ period q = 2 * waveSide q := by
  simp only [waveSide, half, period, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  omega

/-- The physical costs printed in Section 7 hold for both numbered members of
each exchange class, for every nonempty finite alphabet and list of offsets. -/
theorem printed_costs (r e : Nat) (w : Int) (g : Nat) (h : ⟨r,e,w,g⟩ ∈ hostCosts)
    {n : Nat} (hn : 0 < n) (B : Automaton (Fin n)) :
    let t := Route.radius B.nbhd
    let Q := n + (t-1) * n ^ B.nbhd.length
    let L := waveSide Q
    let simulates := fun u => Runs (Rule.ofNat u).ca.step B.step (13*w*L) (42*g*t*L)
    simulates r ∧ simulates e := by
  let t := Route.radius B.nbhd
  let Q := n + (t-1) * n ^ B.nbhd.length
  have size : 2*w*(13 * (half Q : Int)) = 13*w*waveSide Q := by
    rw [(wave_dimensions Q).1, Int.natCast_mul]
    change _ = 13*w*(2 * (half Q : Int))
    ac_rfl
  have delay : g * (21 * period Q * t) = 42 * g * t * waveSide Q := by
    rw [(wave_dimensions Q).2, show 42 = 21 * 2 by decide]
    ac_rfl
  have he : (Rule.ofNat r).exch = Rule.ofNat e := (rows_valid _ h).1
  have run : Runs (Rule.ofNat r).ca.step B.step (2*w*(13 * (half Q : Nat))) (g*(21 * period Q * t)) :=
    (rows_valid _ h).2.trans (planar_exact hn B)
  rw [size, delay] at run
  exact ⟨run, by dsimp only; rw [← he]; exact run.exch⟩

#print axioms hostCosts_distinct
#print axioms printed_costs

#print axioms banks_binary_exact
#print axioms theorem_A
#print axioms theorem_A_wires
#print axioms shared_tiles
#print axioms table_A
#print axioms theorem_A_all
#print axioms theorem_A_numbered
end CA
