import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureGeometricCases
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase13
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase16Geometry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase20Geometry

/-! Vertex constraints and rank bounds exclude the three residual named layouts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureNamedUnsigned

open Finset Q9FourteenPureNamedArithmetic
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureOrbitCover (Case)
open Q9FourteenPureGeometricCases (remainingCases)
open Q9FourteenPureCandidate (Candidate)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport)
open Q9FourteenPureUnsignedRows (cubic_localRules)

private theorem witness {R B : Finset (Q 9)} (h : Candidate R B) {P : Bool → Finset Mask}
    (hR : chosenSupport R false = (P false).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (P true).map cubeMask.toEmbedding) :
    Q9FourteenPureAlignedReplay.Geometry (fun c => if c then B else R) P := by
  refine ⟨?_, h.sep, ?_, ?_, ?_⟩
  · intro c
    cases c
    · exact cubic_localRules h.regularR h.balancedR
    · exact cubic_localRules h.regularB h.balancedB
  · rintro A (ha | ⟨i, ha | ha⟩)
    · exact fun hm => h.inside A hm ha
    · subst A
      exact (h.missing i).1
    · subst A
      exact (h.missing i).2
  · intro c
    cases c
    · exact hR
    · exact hB
  · apply Q9FourteenCounterAssignment.bounds_of_geometry
    · intro c
      cases c
      · exact h.regularR
      · exact h.regularB
    · intro c
      cases c
      · exact h.largeR
      · exact h.largeB
    · exact h.total
    · exact h.disjoint
    · exact h.fibreCapacity

open Classical in
/-- Every residual pair of chosen supports violates cubic incidence or vertex constraints. -/
theorem no_named_unsigned {R B : Finset (Q 9)} (h : Candidate R B) {k : Case}
    (hk : k ∈ remainingCases)
    (hR : chosenSupport R false = (namedRed k).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (namedBlue k).map cubeMask.toEmbedding) : False := by
  simp only [remainingCases, mem_insert, mem_singleton] at hk
  rcases hk with h₂ | h₄ | h₅
  · subst k
    apply Q9FourteenPureCase13.impossible (fun c => if c then B else R)
    exact witness h ((by decide +kernel : namedRed 12 = Q9FourteenPureCase13.layout false) ▸ hR)
      ((by decide +kernel : namedBlue 12 = Q9FourteenPureCase13.layout true) ▸ hB)
  · subst k
    apply Q9FourteenPureCase16Geometry.excludes h
    · rw [hR, show namedRed 15 = Q9FourteenPureCase16Rank.redMasks by decide +kernel]
    · rw [hB, show namedBlue 15 =
        ({0, 2, 3, 5, 6, 9, 10, 12, 13, 14, 15} : Finset Mask) by decide +kernel]
  · subst k
    apply Q9FourteenPureCase20Geometry.excludes h
    · rw [hR, show namedRed 19 =
        ({0, 1, 3, 4, 5, 7, 10, 13, 14} : Finset Mask) by decide +kernel]
    · rw [hB, show namedBlue 19 = Q9FourteenPureCase20Transfer.chosenMasks by decide +kernel]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureNamedUnsigned
