/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase16Geometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transverse rank one and cubic receiver incidence exclude the sixteenth support layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRankIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase16Rank

/-! The sixteenth named layout is inconsistent in the normalized geometry. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16Geometry

open Finset
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureCandidate (Candidate)
open Q9FourteenPureIncidenceRows (support)
open Q9FourteenPureRankIncidence (pureColours)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport)

open Classical in
/-- Exact receiver and chosen counts of the red colour contradict the
direction-resolved capacity inequalities. -/
theorem excludes {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false =
      Q9FourteenPureCase16Rank.redSupport)
    (hB : chosenSupport B false =
      ({0, 2, 3, 5, 6, 9, 10, 12, 13, 14, 15} : Finset Mask).map cubeMask.toEmbedding) : False := by
  have hpure : ∀ c p, p ∈ pureColours c ↔
      p ∈ support pureColours ∅ c ∧ p ∉ support pureColours ∅ (!c) := by decide +kernel
  have hempty : ∀ p, p ∈ (∅ : Finset Mask) ↔
      p ∉ support pureColours ∅ false ∧ p ∉ support pureColours ∅ true := by decide +kernel
  have hB' : chosenSupport B false = (support pureColours ∅ false).map cubeMask.toEmbedding := by
    rw [hB, show ({0, 2, 3, 5, 6, 9, 10, 12, 13, 14, 15} : Finset Mask) =
      support pureColours ∅ false by decide]
  have hR' : chosenSupport R false = (support pureColours ∅ true).map cubeMask.toEmbedding := by
    rw [hR, show Q9FourteenPureCase16Rank.redSupport =
      (support pureColours ∅ true).map cubeMask.toEmbedding by decide]
  obtain ⟨ha, he⟩ := h.swap.profile hpure hempty hB' hR'
  obtain ⟨hc, h₅, h₉⟩ := Q9FourteenPureCase16Rank.red_bank_counts h.regularR h.balancedR hR
  exact Q9FourteenPureRankIncidence.excludes ha he ⟨hc, h₅, h₉⟩

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16Geometry
