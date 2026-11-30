/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9EightPureComplete
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EightPureMixedLower
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyOfGeometry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.TwoEmpty.Q9TwoEmptyOfGeometry

/-! Close the eight-pure branch of the five-free-axis candidate. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureComplete

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9TransverseEdgeProfile (bank)

open Classical in
/-- A balanced 258-point cubic candidate in the five-free-axis branch
cannot have exactly eight pure words in the selected parity. -/
theorem no_eight_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsize : C.card + D.card = 258) (hP : (pureWords C D b g).card = 8) : False := by
  let E := (univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅
  have hcE : E.card ≤ 2 := Q9EightPureMixedLower.empty_chosen_card_le_two b g e
    hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing hsize hP
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with h₀ | h₁ | h₂
  · have hEmpty : E = ∅ := card_eq_zero.mp h₀
    have hfull (p : Q 4) : (bank (C ∪ D) g b p).Nonempty := by
      by_contra hp
      have hmem : p ∈ E := mem_filter.mpr ⟨mem_univ _, not_nonempty_iff_eq_empty.mp hp⟩
      rw [hEmpty] at hmem
      exact notMem_empty _ hmem
    exact Q9EightPureExclusion.no_eight_occupied_pure b e g
      hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing hP hfull hsize
  · exact Q9OneEmptyOfGeometry.no_one_empty b e g hcover hsep hinside hc hd hrC hrD
      hj hk hjk hmissing hsize hP h₁
  · exact Q9TwoEmptyOfGeometry.no_two_empty b e g hcover hsep hinside hc hd hrC hrD hsize hP h₂

#print axioms no_eight_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureComplete
