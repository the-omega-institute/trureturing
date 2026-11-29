/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FullyExposedSevenPureExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The four-coordinate action and exact incidence contradictions exclude seven pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ExposedSingletonOrbits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch01
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch02
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch03
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch04
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch05
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch06
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch07
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch08
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch09
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch10
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch11
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch12
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch13
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch14
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.ExposedRays.Batch15

/-! Coordinate normalization and exact inequalities for the seven-pure branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FullyExposedSevenPureExclusion

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask)
open Q9GeometricNumericalBridge (SevenPureLayout ProbeBounds)
open Q9SevenPureNumericalProfile (Counts Admissible)
open Q9ExposedSingletonOrbits (layout representatives admissible_normal_form)

set_option maxHeartbeats 1500000 in
-- Splitting the finite representative set has one branch per layout.
private theorem no_representative {A : Finset Mask} (hA : A ∈ representatives)
    {K : Counts} (h : Admissible K (layout A)) (hb : ProbeBounds K) : False := by
  have hif : Admissible K (fun c => if c then A else {0}) := by
    have hl : (fun c : Bool => if c then A else {0}) = layout A := by
      funext c
      cases c <;> rfl
    rwa [hl]
  simp only [representatives, mem_insert, mem_singleton] at hA
  rcases hA with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_layout_3_5_6_7_9_10 hif hb
  · exact no_layout_3_5_6_7_9_11 hif hb
  · exact no_layout_3_5_6_7_9_14 hif hb
  · exact no_layout_3_5_6_7_11_13 hif hb
  · exact no_layout_3_5_6_9_10_12 hif hb
  · exact no_layout_3_5_6_9_10_13 hif hb
  · exact no_layout_3_5_6_9_10_15 hif hb
  · exact no_layout_3_5_6_9_11_13 hif hb
  · exact no_layout_3_5_6_9_11_14 hif hb
  · exact no_layout_3_5_6_9_11_15 hif hb
  · exact no_layout_3_5_6_9_14_15 hif hb
  · exact Q9PureInvariantCut.no_invariant_layout (by decide +kernel) h
  · exact no_layout_3_5_6_11_13_15 hif hb
  · exact no_layout_3_5_7_9_11_13 hif hb
  · exact no_layout_3_5_7_9_11_14 hif hb
  · exact no_layout_3_5_7_9_11_15 hif hb
  · exact no_layout_3_5_7_9_14_15 hif hb
  · exact no_layout_3_5_7_10_11_12 hif hb
  · exact no_layout_3_5_7_10_11_13 hif hb
  · exact no_layout_3_5_7_10_11_15 hif hb
  · exact no_layout_3_5_7_10_12_14 hif hb
  · exact no_layout_3_5_7_10_12_15 hif hb
  · exact no_layout_3_5_7_10_13_14 hif hb
  · exact no_layout_3_5_7_10_13_15 hif hb
  · exact no_layout_3_5_7_10_14_15 hif hb
  · exact no_layout_3_5_7_11_13_14 hif hb
  · exact Q9PureInvariantCut.no_invariant_layout (by decide +kernel) h
  · exact no_layout_3_5_7_11_14_15 hif hb
  · exact no_layout_3_5_10_13_14_15 hif hb
  · exact no_layout_3_5_11_13_14_15 hif hb
  · exact no_layout_3_7_11_12_13_14 hif hb
  · exact no_layout_3_7_11_12_13_15 hif hb

/-- A fully exposed seven-pure layout cannot support the transverse incidence profile. -/
theorem no_admissible {K : Counts} {L : Bool → Finset Mask}
    (h : Admissible K L) (hb : ProbeBounds K) (hL : SevenPureLayout L) : False := by
  obtain ⟨A, hA, T, hT, hB⟩ := admissible_normal_form h hb hL
  exact no_representative hA hT hB

open Classical in
/-- In the inactive-contact five-cube branch of the 258-point problem,
the seven-pure-fibre configuration is impossible. -/
theorem no_seven_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258)
    (hseven : (Q9GeometricNumericalBridge.pureWords C D b g).card = 7) : False := by
  obtain ⟨h, hL, hb⟩ :=
    Q9GeometricNumericalBridge.of_seven_pure b e g hcover hsep hinside hj hk hjk hmissing
      hc hd hrC hrD hsize hseven
  exact no_admissible h hb hL

#print axioms no_admissible
#print axioms no_seven_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FullyExposedSevenPureExclusion
