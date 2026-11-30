/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase20Geometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transverse proportionality and cubic receiver incidence exclude the twentieth support layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase20Incidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase20Transfer

/-! The twentieth named layout is inconsistent in the normalized geometry. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Geometry

open Finset
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureCandidate (Candidate)
open Q9FourteenPureIncidenceRows (support)
open Q9FourteenPureCase20Incidence (pureColours)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport)

open Classical in
/-- Exact receiver and chosen counts of the blue colour contradict the
direction-resolved capacity inequalities. -/
theorem excludes {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false =
      ({0, 1, 3, 4, 5, 7, 10, 13, 14} : Finset Mask).map cubeMask.toEmbedding)
    (hB : chosenSupport B false =
      Q9FourteenPureCase20Transfer.chosenMasks.map cubeMask.toEmbedding) : False := by
  have hpure : ∀ c p, p ∈ pureColours c ↔
      p ∈ support pureColours ∅ c ∧ p ∉ support pureColours ∅ (!c) := by decide +kernel
  have hempty : ∀ p, p ∈ (∅ : Finset Mask) ↔
      p ∉ support pureColours ∅ false ∧ p ∉ support pureColours ∅ true := by decide +kernel
  have hB' : chosenSupport B false = (support pureColours ∅ false).map cubeMask.toEmbedding := by
    rw [hB, show Q9FourteenPureCase20Transfer.chosenMasks = support pureColours ∅ false by decide]
  have hR' : chosenSupport R false = (support pureColours ∅ true).map cubeMask.toEmbedding := by
    rw [hR, show ({0, 1, 3, 4, 5, 7, 10, 13, 14} : Finset Mask) = support pureColours ∅ true
      by decide]
  obtain ⟨ha, he⟩ := h.swap.profile hpure hempty hB' hR'
  obtain ⟨hc, hf⟩ := Q9FourteenPureCase20Transfer.chosen_and_receiver_counts h.regularB h.balancedB hB
  exact Q9FourteenPureCase20Incidence.excludes ha he ⟨hc, hf⟩

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Geometry
