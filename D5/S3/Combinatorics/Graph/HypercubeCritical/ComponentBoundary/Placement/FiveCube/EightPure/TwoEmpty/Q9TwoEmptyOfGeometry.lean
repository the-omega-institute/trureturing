/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/TwoEmpty/Q9TwoEmptyOfGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.TwoEmpty.Q9TwoEmptyCover
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge

/-! Exclude two empty chosen-parity banks in the eight-pure geometric branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoEmptyOfGeometry

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions directions_card)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9GeometricNumericalBridge (pureWords)
open Q9TransverseEdgeProfile (bank mem_bank)
open SupportedEigenSaturation (selected_neighbor_card)
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

open Classical in
/-- The five-free-axis, eight-pure branch has no configuration with exactly two
empty banks in the selected parity. -/
theorem no_two_empty {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258) (hP : (pureWords C D b g).card = 8)
    (hE : ((univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅).card = 2) :
    False := by
  let U := C ∪ D
  let P := (pureWords C D b g).map cubeMask.symm.toEmbedding
  let E := ((univ : Finset (Q 4)).filter (fun p => bank U g b p = ∅)).map
    cubeMask.symm.toEmbedding
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hno (x : Q 9) (hx : x ∈ C) (y : Q 9) (hy : y ∈ D) :
      ¬ (hypercube 9).Adj x y := by
    change hammingDist x y ≠ 1
    have := hsep x hx y hy
    omega
  have hbal : IsBalanced U := balanced_union hCD hno hc hd
  have hdeg (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hxc | hxd
    · have h : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left fun hy => hno x hxc _ hy (BalancedCriticalSpectrum.flip_adj x i)
      rw [h, regular_directions C hrC hxc]
    · have h : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right fun hy => hno _ hy x hxd (BalancedCriticalSpectrum.flip_adj x i).symm
      rw [h, regular_directions D hrD hxd]
  have hreg : ((hypercube 9).induce (U : Set (Q 9))).IsRegularOfDegree 3 := by
    intro x
    have h := hdeg x.val x.property
    rw [directions_card] at h
    have he : U.filter (fun y => (hypercube 9).Adj x.val y) =
        (hypercube 9).neighborFinset x.val ∩ U := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [he, selected_neighbor_card x.property] at h
    exact h
  have hsizeU : U.card = 258 := by rw [show U = C ∪ D from rfl, card_union_of_disjoint hCD, hsize]
  have hPmem (p : Mask) : p ∈ P ↔
      ((bank C g b (cubeMask p)).Nonempty ∧ bank D g b (cubeMask p) = ∅) ∨
      (bank C g b (cubeMask p) = ∅ ∧ (bank D g b (cubeMask p)).Nonempty) := by
    simp only [P, mem_map_equiv, Equiv.symm_symm, pureWords, mem_filter, mem_univ, true_and]
  have hEmem (p : Mask) : p ∈ E ↔ bank U g b (cubeMask p) = ∅ := by
    simp only [E, mem_map_equiv, Equiv.symm_symm, mem_filter, mem_univ, true_and]
  have hbank (p : Mask) : bank U g b (cubeMask p) =
      bank C g b (cubeMask p) ∪ bank D g b (cubeMask p) := by
    ext x
    simp only [U, mem_bank, mem_union]
    tauto
  have hdis : Disjoint P E := disjoint_left.mpr fun p hp he => by
    rw [hEmem, hbank, union_eq_empty] at he
    rw [hPmem, nonempty_iff_ne_empty, nonempty_iff_ne_empty] at hp
    tauto
  have hm (p : Mask) (hp : p ∈ Q9EmptyBankFlow.mixed P E) :
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty := by
    simp only [Q9EmptyBankFlow.mixed, mem_sdiff, mem_univ, true_and, mem_union,
      hPmem, hEmem, hbank, union_eq_empty, nonempty_iff_ne_empty] at hp ⊢
    tauto
  have h := Q9EmptyBankFlow.feasible_of_geometry b e g hcover hsep hinside hc hd hrC hrD
    hbal hreg hsizeU P E (fun p hp => (hEmem p).mp hp) hm
  exact Q9TwoEmptyCover.no_two_empty h (by simpa only [P, card_map] using hP)
    (by simpa only [E, U, card_map] using hE) hdis

#print axioms no_two_empty

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoEmptyOfGeometry
