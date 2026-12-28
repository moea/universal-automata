import CatalogueSize
import StaggeredCodes
import StaggeredPairs
import TheoremA
import TowerTransfer
import Circuits.R452
import Circuits.R1476
import Circuits.R1736
import Circuits.R1808
import Circuits.R1816
import Circuits.R1872
import Circuits.R1880
import Circuits.R1988
import Circuits.R3200
import Circuits.R3208
import Circuits.R3216
import Circuits.R3232
import Circuits.R3240
import Circuits.R3248
import Circuits.R3264
import Circuits.R3272
import Circuits.R3280
import Circuits.R3296
import Circuits.R3304
import Circuits.R3712
import Circuits.R3720
import Circuits.R3744
import Circuits.R3776
import Circuits.R3784
import Circuits.R3808

/-! All three families have a halting reduction via the Rule 54 detector.
The numerical checks below also cover the extension by 1121, whose
reduction via Rule 110 is supplied separately in UniversalCount. -/
namespace CA.Weak
open Detector CA.Strip54

/-- The five direct families of Theorem F, in the order of their certificates. -/
def extra : List Nat :=
  Periodic.cert.map Prod.fst ++ Window.cert.map Prod.fst ++ Pairs.cert.map Prod.fst ++
    Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst)

/-- The intrinsic, direct and circuit families in certificate order. -/
def allRules := allIntrinsic ++ extra ++ rulesD

/-- One additional representative with a direct Rule 110 strip. -/
def augmented := 1121 :: allRules

theorem extra_rules (n : Nat) (hn : n ∈ extra) : Universal (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at hn
  rcases hn with (((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · exact columns a ha
  · exact windows a ha
  · exact pairs a ha
  · exact Staggered.universal (Staggered.valid a ha)
  · exact Staggered.Double.universal (Staggered.Double.valid a ha)

private def HasTower (n : Nat) : Prop :=
  ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v

private def witness {n W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (h : RunsRule54With (Rule.ofNat n) W H G d s p v) (hd : d < G) :
    {n : Nat // HasTower n} :=
  ⟨n, W, H, G, d, s, p, v, hd, h⟩

/-- Each import supplies its own rule number, geometry and readout. -/
private def certified : List {n : Nat // HasTower n} := [
  witness Circuit452.runs (by decide),
  witness Circuit1476.runs (by decide),
  witness Circuit1736.runs (by decide),
  witness Circuit1808.runs (by decide),
  witness Circuit1816.runs (by decide),
  witness Circuit1872.runs (by decide),
  witness Circuit1880.runs (by decide),
  witness Circuit1988.runs (by decide),
  witness Circuit3200.runs (by decide),
  witness Circuit3208.runs (by decide),
  witness Circuit3216.runs (by decide),
  witness Circuit3232.runs (by decide),
  witness Circuit3240.runs (by decide),
  witness Circuit3248.runs (by decide),
  witness Circuit3264.runs (by decide),
  witness Circuit3272.runs (by decide),
  witness Circuit3280.runs (by decide),
  witness Circuit3296.runs (by decide),
  witness Circuit3304.runs (by decide),
  witness Circuit3712.runs (by decide),
  witness Circuit3720.runs (by decide),
  witness Circuit3744.runs (by decide),
  witness Circuit3776.runs (by decide),
  witness Circuit3784.runs (by decide),
  witness Circuit3808.runs (by decide)]

/-- Each class of Theorem D has a Rule 54 tower for every input and generation. -/
theorem circuits (n : Nat) (hn : n ∈ rulesD) :
    ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v := by
  have index : certified.map Subtype.val = rulesD := rfl
  rw [← index, List.mem_map] at hn
  obtain ⟨w, _, rfl⟩ := hn
  exact w.property

/-- The same geometry works for the exchanged rule with the opposite readout. -/
theorem circuits_exchange (n : Nat) (hn : n ∈ rulesD) :
    ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v ∧
      RunsRule54With (Rule.ofNat n).exch W H G d s p (!v) := by
  obtain ⟨W, H, G, d, s, p, v, delay, sim⟩ := circuits n hn
  exact ⟨W, H, G, d, s, p, v, delay, sim, sim.exch⟩

theorem all_towers54 (n : Nat) (hn : n ∈ rulesD) : Universal (Rule.ofNat n) := by
  obtain ⟨_, _, _, _, _, _, _, delay, sim⟩ := circuits n hn
  exact circuit54 (by omega) sim

theorem unconditional_rules (n : Nat) (hn : n ∈ allRules) : Universal (Rule.ofNat n) := by
  simp only [allRules, List.mem_append] at hn
  rcases hn with (ha | hf) | hd
  · exact intrinsic54 (theorem_A_all n ha).1
  · exact extra_rules n hf
  · exact all_towers54 n hd

/-- Append only the exchanges different from the supplied representatives. -/
def withExchanges (xs : List Nat) : List Nat :=
  xs ++ (xs.filter fun n => Pairs.exchangeNumber n != n).map Pairs.exchangeNumber

private def roundTrip (n : Nat) : Prop :=
  let r := (Rule.ofNat n).exch
  let s := Rule.ofNat (Pairs.exchangeNumber n)
  ∀ i : Fin 6, s.born i = r.born i ∧ s.surv i = r.surv i

private instance (n : Nat) : Decidable (roundTrip n) := by unfold roundTrip; infer_instance

/-- Finite part of the counting argument, shared by the three bounds. -/
private def counts (xs : List Nat) (k m : Nat) : Prop :=
  xs.length = k ∧ (xs.map representative).Nodup ∧
    (withExchanges xs).length = m ∧ (withExchanges xs).Nodup ∧
    (∀ n ∈ withExchanges xs, n < 4096) ∧ (∀ n ∈ xs, roundTrip n)

private instance (xs : List Nat) (k m : Nat) : Decidable (counts xs k m) := by
  unfold counts
  infer_instance

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem staggered_counts :
    Staggered.cert.length = 146 ∧ Staggered.Double.cert.length = 21 ∧
    (withExchanges (Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst))).length = 320 :=
  by decide +kernel

private theorem direct_counts : counts extra 296 572 := by decide +kernel
private theorem combined_counts : counts allRules 334 648 := by decide +kernel
private theorem augmented_counts : counts augmented 335 650 := by decide +kernel
end

private theorem include_exchanges (xs : List Nat) (numbers : ∀ n ∈ xs, roundTrip n)
    (h : ∀ n ∈ xs, Universal (Rule.ofNat n)) :
    ∀ n ∈ withExchanges xs, Universal (Rule.ofNat n) := by
  intro n hn
  rw [withExchanges,List.mem_append,List.mem_map] at hn
  rcases hn with hn|⟨m,hm,rfl⟩
  · exact h _ hn
  have mem := (List.mem_filter.mp hm).1
  have e := numbers m mem
  have eq : Rule.ofNat (Pairs.exchangeNumber m) = (Rule.ofNat m).exch := by
    have b := funext fun i => (e i).1
    have s := funext fun i => (e i).2
    exact (congrArg (fun f => Rule.mk f (Rule.ofNat (Pairs.exchangeNumber m)).surv) b).trans
      (congrArg (Rule.mk (Rule.ofNat m).exch.born) s)
  rw [eq]
  exact (h m mem).exchange

/-- Both counts are accompanied by proofs of membership in the rule space,
distinctness and a halting reduction for every listed rule number. -/
def Bound (xs : List Nat) (count numbered : Nat) : Prop :=
  classes.length = 2080 ∧ xs.length = count ∧ (xs.map representative).Nodup ∧
  (∀ n ∈ xs, representative n ∈ classes) ∧
  (withExchanges xs).length = numbered ∧ (withExchanges xs).Nodup ∧
  ∀ n ∈ withExchanges xs, n < 4096 ∧ Universal (Rule.ofNat n)

private theorem from_list {xs : List Nat} {k m : Nat} (hc : counts xs k m)
    (proved : ∀ n ∈ xs, Universal (Rule.ofNat n)) : Bound xs k m := by
  obtain ⟨len,distinct,size,unique,range,numbers⟩ := hc
  exact ⟨catalogue_size.1,len,distinct,fun n hn =>
    representative_mem (range n (List.mem_append.mpr (.inl hn))),size,unique,
    fun n hn => ⟨range n hn,include_exchanges xs numbers proved n hn⟩⟩

/-- The direct Rule 54 codes with their exchanges. -/
theorem rule54_bound : Bound extra 296 572 :=
  from_list direct_counts extra_rules

/-- The fixed three-cell Rule 54 detector suffices for the entire catalogue. -/
theorem unconditional_bound : Bound allRules 334 648 :=
  from_list combined_counts unconditional_rules

/-- Only the extra representative requires a separate reduction. -/
theorem extend (h : Universal (Rule.ofNat 1121)) : Bound augmented 335 650 := by
  apply from_list augmented_counts
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact h
  · exact unconditional_rules n hn

end CA.Weak
