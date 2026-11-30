/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureGeometricCases
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourteen-pure branch of the five-cube geometry has only three remaining support pairs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureReduction
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPurePrismGeometry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase7Replay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase10OfGeometry

/-! Use the prism contradiction and the two verified vertex-level exclusions
to reduce the original geometric branch to three named support pairs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureGeometricCases

open Finset Q9FourteenPureNamedArithmetic
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureOrbitCover (Case)
open Q9FourteenPureReduction (Standard exists_residual_geometry)
open Q9FourteenPureCandidate (Candidate)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport)

def remainingCases : Finset Case := {12, 15, 19}

private theorem excludes_first {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (namedRed 6).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (namedBlue 6).map cubeMask.toEmbedding) : False := by
  apply Q9FourteenPureCase7Replay.no_adjacent_mixed_case7 h.regularR h.regularB
      h.balancedR h.balancedB h.sep h.inside h.missing
  · rw [hR, show namedRed 6 = ({0, 1, 3, 5, 9, 10, 11, 15} : Finset Mask) by decide +kernel]
  · rw [hB, show namedBlue 6 = ({0, 1, 2, 4, 6, 7, 8, 12, 13, 14} : Finset Mask) by decide +kernel]

private theorem excludes_second {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (namedRed 9).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (namedBlue 9).map cubeMask.toEmbedding) : False := by
  apply Q9FourteenPureCase10OfGeometry.no_case10_of_cubics h.regularR h.regularB
      h.balancedR h.balancedB h.largeR h.sep h.inside h.missing
  · rw [hR, show namedRed 9 = ({0, 1, 2, 3, 4, 5, 8, 9} : Finset Mask) by decide +kernel]
  · rw [hB, show namedBlue 9 = ({0, 1, 6, 7, 10, 11, 12, 13, 14, 15} : Finset Mask) by decide +kernel]

private theorem excludes_prism {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (namedRed 13).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (namedBlue 13).map cubeMask.toEmbedding) : False := by
  apply Q9FourteenPurePrismGeometry.excludes h
  · rw [hR, show namedRed 13 = ({0, 1, 3, 4, 5, 7, 9, 13} : Finset Mask) by decide +kernel]
  · rw [hB, show namedBlue 13 = ({0, 2, 3, 6, 8, 10, 11, 12, 14, 15} : Finset Mask)
      by decide +kernel]

/-- The fourteen-pure geometric candidate, if it exists, lies in one of three
orbits after transverse relabeling and colour exchange. -/
theorem exists_remaining_geometry {R B : Finset (Q 9)} (h : Standard R B) :
    ∃ (R' B' : Finset (Q 9)) (k : Case), k ∈ remainingCases ∧ Candidate R' B' ∧
      chosenSupport R' false = (namedRed k).map cubeMask.toEmbedding ∧
      chosenSupport B' false = (namedBlue k).map cubeMask.toEmbedding := by
  obtain ⟨R', B', k, hk, h', hR, hB⟩ := exists_residual_geometry h
  simp only [Q9FourteenPureArithmetic.unsignedCases, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excludes_first h' hR hB).elim
  · exact (excludes_second h' hR hB).elim
  · exact ⟨R', B', 12, by decide, h', hR, hB⟩
  · exact (excludes_prism h' hR hB).elim
  · exact ⟨R', B', 15, by decide, h', hR, hB⟩
  · exact ⟨R', B', 19, by decide, h', hR, hB⟩

#print axioms exists_remaining_geometry

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureGeometricCases
