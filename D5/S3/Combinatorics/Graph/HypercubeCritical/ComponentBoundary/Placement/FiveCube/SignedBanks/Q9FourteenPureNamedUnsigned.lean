import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureGeometricCases
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase13
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase16
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase20

/-! Vertex-level constraints exclude the six residual named layouts. -/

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
/-- Every named residual pair of chosen supports violates the cubic vertex constraints. -/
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
    apply Q9FourteenPureCase16.impossible (fun c => if c then B else R)
    exact witness h ((by decide +kernel : namedRed 15 = Q9FourteenPureCase16.layout false) ▸ hR)
      ((by decide +kernel : namedBlue 15 = Q9FourteenPureCase16.layout true) ▸ hB)
  · subst k
    apply Q9FourteenPureCase20.impossible (fun c => if c then B else R)
    exact witness h ((by decide +kernel : namedRed 19 = Q9FourteenPureCase20.layout false) ▸ hR)
      ((by decide +kernel : namedBlue 19 = Q9FourteenPureCase20.layout true) ▸ hB)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureNamedUnsigned
