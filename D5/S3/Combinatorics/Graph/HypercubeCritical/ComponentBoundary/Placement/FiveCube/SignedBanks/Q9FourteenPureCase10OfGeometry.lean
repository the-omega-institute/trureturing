import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase10Replay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase10OfGeometry

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FourteenPureUnsignedRows (cubic_localRules)
open Q9FourteenPureCase10Replay (no_case10)
open Q9FourteenCounterCounts (positive chosenWords count_chosen_min)
open private minimumInputs inputWords from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase10Replay

private theorem input_words_eq : inputWords = chosenWords := by decide +kernel

private theorem input_eq : minimumInputs = positive false chosenWords := by
  rw [minimumInputs, input_words_eq]
  rfl

open Classical in
/-- The size bound of the first colour supplies the only cardinality row
needed to exclude this normalized pair of chosen bank supports. -/
theorem no_case10_of_cubics {R B : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B) (hsize : 66 ≤ R.card)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements R B false 2,
      ¬ T ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 9)))
    (hmiss : ∀ i : Fin 4,
      ({0, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2 ∧
      ({1, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2)
    (hR : chosenSupport R false = ({0, 1, 2, 3, 4, 5, 8, 9} : Finset Mask).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = ({0, 1, 6, 7, 10, 11, 12, 13, 14, 15} : Finset Mask).map cubeMask.toEmbedding) : False := by
  let S : Bool → Finset (Q 9) := fun c => if c then B else R
  refine no_case10 S ⟨?_, hsep, ?_, ?_, ?_⟩
  · intro c
    cases c
    · exact cubic_localRules hr hbR
    · exact cubic_localRules hs hbB
  · intro T hT
    rcases hT with hin | ⟨i, hi | hi⟩
    · exact fun hm => hinside T hm hin
    · subst T
      exact (hmiss i).1
    · subst T
      exact (hmiss i).2
  · intro c
    cases c
    · exact hR
    · exact hB
  · rw [input_eq]
    exact count_chosen_min S false hr hsize

#print axioms no_case10_of_cubics

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase10OfGeometry
