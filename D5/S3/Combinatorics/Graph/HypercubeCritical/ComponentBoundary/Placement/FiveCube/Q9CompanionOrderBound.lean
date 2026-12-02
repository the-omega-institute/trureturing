/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9CompanionOrderBound
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: The ambient order 258 forces every balanced cubic component to use at least eleven edges in each direction. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9Gray54ExtensionBound
import D5.S3.Combinatorics.Graph.HypercubeCritical.SixtyPointSupport.Q9SixtyExclusionProbe

/-! Ambient packing bounds the component order and its direction totals. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement

open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q directionEdges direction_edge_count)

open Classical in
/-- In a subcubic ambient support of size 258, a nonempty balanced cubic
support closed under ambient edges has at least 66 points. -/
theorem companion_order_ge_sixty_six {U S : Finset (Q 9)} (hU : U.card = 258)
    (hdeg : ∀ x : (U : Set (Q 9)), ((hypercube 9).induce (U : Set (Q 9))).degree x ≤ 3)
    (hS : S.Nonempty)
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (hb : BalancedCriticalSpectrum.IsBalanced S)
    (hsub : S ⊆ U)
    (hclosed : ∀ x ∈ S, ∀ y ∈ U, (hypercube 9).Adj x y → y ∈ S) :
    66 ≤ S.card := by
  classical
  have h54 : 54 ≤ S.card := by
    by_contra! hsmall
    exact BalancedCubeFiftyFourLowerBound.result ⟨S, hS, hr, hb, hsmall⟩
  have hnot54 : S.card ≠ 54 := by
    intro h
    have hspan := Q9Gray54ExtensionBound.card_le_of_balanced_cubic_fifty_four
      U S h hr hb hsub hclosed hdeg
    omega
  have hnot60 : S.card ≠ 60 := fun h =>
    Q9SixtyExclusionProbe.result ⟨S, h, hr, hb⟩
  have hmultiple : 6 * directionEdges S 0 = S.card := by
    simpa using direction_edge_count (d := 3) S hr hb 0
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
