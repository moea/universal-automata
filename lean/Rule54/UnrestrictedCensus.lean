import LowerBound
import CircuitStamp
import SparsePattern
import WireOccurrence.R452
import WireOccurrence.R1476
import WireOccurrence.R1736
import WireOccurrence.R1808
import WireOccurrence.R1816
import WireOccurrence.R1872
import WireOccurrence.R1880
import WireOccurrence.R1988
import WireOccurrence.R3200
import WireOccurrence.R3208
import WireOccurrence.R3216
import WireOccurrence.R3232
import WireOccurrence.R3240
import WireOccurrence.R3248
import WireOccurrence.R3264
import WireOccurrence.R3272
import WireOccurrence.R3280
import WireOccurrence.R3296
import WireOccurrence.R3304
import WireOccurrence.R3712
import WireOccurrence.R3720
import WireOccurrence.R3744
import WireOccurrence.R3776
import WireOccurrence.R3784
import WireOccurrence.R3808

/-! Any elementary time and any integer translation in both directions.
The direct and circuit observers share one finite-list predicate. -/
namespace CA.Weak
open Detector

namespace CircuitOccurrence

private def certified : List {n : Nat // Rows (Rule.ofNat n)} :=
  [⟨81,stripeRows⟩,
   ⟨452,wireRows Host452.valid Host452.model Host452.aligned (by decide)⟩,
   ⟨1476,wireRows Host1476.valid Host1476.model Host1476.aligned (by decide)⟩,
   ⟨1736,wireRows Host1736.valid Host1736.model Host1736.aligned (by decide)⟩,
   ⟨1808,wireRows Host1808.valid Host1808.model Host1808.aligned (by decide)⟩,
   ⟨1816,wireRows Host1816.valid Host1816.model Host1816.aligned (by decide)⟩,
   ⟨1872,wireRows Host1872.valid Host1872.model Host1872.aligned (by decide)⟩,
   ⟨1880,wireRows Host1880.valid Host1880.model Host1880.aligned (by decide)⟩,
   ⟨1988,wireRows Host1988.valid Host1988.model Host1988.aligned (by decide)⟩,
   ⟨3200,wireRows Host3200.valid Host3200.model Host3200.aligned (by decide)⟩,
   ⟨3208,wireRows Host3208.valid Host3208.model Host3208.aligned (by decide)⟩,
   ⟨3216,wireRows Host3216.valid Host3216.model Host3216.aligned (by decide)⟩,
   ⟨3232,wireRows Host3232.valid Host3232.model Host3232.aligned (by decide)⟩,
   ⟨3240,wireRows Host3240.valid Host3240.model Host3240.aligned (by decide)⟩,
   ⟨3248,wireRows Host3248.valid Host3248.model Host3248.aligned (by decide)⟩,
   ⟨3264,wireRows Host3264.valid Host3264.model Host3264.aligned (by decide)⟩,
   ⟨3272,wireRows Host3272.valid Host3272.model Host3272.aligned (by decide)⟩,
   ⟨3280,wireRows Host3280.valid Host3280.model Host3280.aligned (by decide)⟩,
   ⟨3296,wireRows Host3296.valid Host3296.model Host3296.aligned (by decide)⟩,
   ⟨3304,wireRows Host3304.valid Host3304.model Host3304.aligned (by decide)⟩,
   ⟨3712,wireRows Host3712.valid Host3712.model Host3712.aligned (by decide)⟩,
   ⟨3720,wireRows Host3720.valid Host3720.model Host3720.aligned (by decide)⟩,
   ⟨3744,wireRows Host3744.valid Host3744.model Host3744.aligned (by decide)⟩,
   ⟨3776,wireRows Host3776.valid Host3776.model Host3776.aligned (by decide)⟩,
   ⟨3784,wireRows Host3784.valid Host3784.model Host3784.aligned (by decide)⟩,
   ⟨3808,wireRows Host3808.valid Host3808.model Host3808.aligned (by decide)⟩]

theorem catalogueRows {n : Nat} (hn : n ∈ rulesD) : Rows (Rule.ofNat n) := by
  have index : certified.map Subtype.val = rulesD := rfl
  rw [← index,List.mem_map] at hn
  obtain ⟨w,_,rfl⟩ := hn
  exact w.property

theorem catalogue {n : Nat} (hn : n ∈ rulesD) :
    Recognises (Rule.ofNat n) ∧ Recognises (Rule.ofNat n).exch := by
  have h := (catalogueRows hn).recognises
  exact ⟨h,h.exchange⟩

theorem Recognises.observes {r : Rule} (h : Recognises r) : Observes r 12 := by
  obtain ⟨s,c,bound,_,test⟩ := h
  exact Observes.circuit test bound

theorem unrestricted {n : Nat} (hn : n ∈ rulesD) :
    Observes (Rule.ofNat n) 12 ∧ Observes (Rule.ofNat n).exch 12 :=
  ⟨(catalogue hn).1.observes,(catalogue hn).2.observes⟩

end CircuitOccurrence

theorem unrestricted_pair (i : Nat) (hi : i ∈ extra ++ rulesD) :
    Observes (Rule.ofNat i) 456 ∧ Observes (Rule.ofNat i).exch 456 := by
  rcases List.mem_append.mp hi with mem|mem
  · obtain ⟨a,b⟩ := Occurrence.unrestricted mem
    exact ⟨Observes.direct a, Observes.direct b⟩
  · obtain ⟨a,b⟩ := CircuitOccurrence.unrestricted mem
    exact ⟨a.mono (by decide),b.mono (by decide)⟩

/-- All 624 numbered rules from the 322 direct and circuit classes
recognise halting by occurrence of one fixed finite pattern per rule. -/
theorem unrestricted_census :
    let xs := extra ++ rulesD
    xs.length = 322 ∧ (xs.map Strip54.representative).Nodup ∧
    (withExchanges xs).length = 624 ∧ (withExchanges xs).Nodup ∧
    ∀ n ∈ withExchanges xs, n < 4096 ∧ Observes (Rule.ofNat n) 456 := by
  obtain ⟨_,len,distinct,_,size,unique,known⟩ := census_bound
  refine ⟨len,distinct,size,unique,fun n hn => ⟨(known n hn).1,?_⟩⟩
  exact census_numbers (P:=fun r => Observes r 456) unrestricted_pair n hn

end CA.Weak
