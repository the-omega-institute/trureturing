/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FreeTwistPair
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distance-four free supports constrain a three-term shell relation. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.HuangThreeColumnIntegrality
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport

/-! The signed free twist expands a two-site field to at least six sites. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FreeTwistPair

open Finset
open scoped symmDiff
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (flip_injective)
open Q9ModThreeTransverseCompression (freeTwist freeSignAction)
open Q9IsotropicHuang (flipSign)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport
  (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private freeAction_apply freeSignAction_apply freeSignAction_square from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private flipSign_unit from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedExclusion

local notation "flip" => BalancedCriticalSpectrum.flip
local notation "𝔽₃" => ZMod 3

open Classical in
private def neighbors (x : Q 5) : Finset (Q 5) := univ.image (flip x)

open Classical in
private theorem card_neighbors (x : Q 5) : (neighbors x).card = 5 := by
  rw [neighbors, card_image_of_injective _ (flip_injective x), card_univ, Fintype.card_fin]

open Classical in
private theorem common_neighbors_le_two {x y : Q 5} (hxy : x ≠ y) :
    (neighbors x ∩ neighbors y).card ≤ 2 := by
  let g := cubeFinsetEquiv 5
  have hs (z : Q 5) : (neighbors z).map g.toEmbedding =
      ComponentBoundary.HuangThreeColumnIntegrality.neighbors (g z) := by
    rw [neighbors, map_eq_image, image_image, ComponentBoundary.HuangThreeColumnIntegrality.neighbors]
    congr 1
    funext i
    exact cubeFinsetEquiv_flip z i
  rw [← card_map (f := g.toEmbedding) (s := neighbors x ∩ neighbors y), map_inter, hs x, hs y]
  exact ComponentBoundary.HuangThreeColumnIntegrality.common_neighbors_card_le_two
    (fun h => hxy (g.injective h))

private theorem nonzero_of_unique {f : Q 5 → 𝔽₃} {z : Q 5} {i : Fin 5}
    (hi : f (flip z i) ≠ 0) (hz : ∀ j : Fin 5, j ≠ i → f (flip z j) = 0) :
    freeTwist f z ≠ 0 := by
  have hsign : freeSignAction f (flip z i) ≠ 0 := by
    intro h
    have hh := congrFun (freeSignAction_square f) (flip z i)
    rw [freeSignAction_apply (freeSignAction f), h, mul_zero] at hh
    exact hi hh.symm
  rw [freeTwist, Module.End.mul_apply, freeAction_apply, sum_eq_single i]
  · rcases flipSign_unit z i with h | h <;> simpa only [h, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, neg_ne_zero] using hsign
  · intro j _ hj
    simp only [freeSignAction_apply, hz j hj, mul_zero]
  · intro hn
    exact (hn (mem_univ _)).elim

open Classical in
/-- The free twist is nonzero on the symmetric difference of the
neighbourhoods of the two support sites, which has at least six vertices. -/
theorem six_le_freeTwist_support_of_pair {f : Q 5 → 𝔽₃} {x y : Q 5} (hxy : x ≠ y)
    (hf : (univ.filter fun z => f z ≠ 0) = {x, y}) :
    6 ≤ (univ.filter fun z => freeTwist f z ≠ 0).card := by
  have hfs (z : Q 5) : f z ≠ 0 ↔ z = x ∨ z = y := by
    have h : z ∈ (univ.filter fun r => f r ≠ 0) ↔ z ∈ ({x, y} : Finset (Q 5)) := by rw [hf]
    simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using h
  have hN (w z : Q 5) : z ∈ neighbors w ↔ ∃ i : Fin 5, flip z i = w := by
    simp only [neighbors, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, BalancedCriticalSpectrum.flip_flip w i⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← hi, BalancedCriticalSpectrum.flip_flip]⟩
  have hx (z : Q 5) (hz : z ∈ neighbors x) (hn : z ∉ neighbors y) : freeTwist f z ≠ 0 := by
    obtain ⟨i, hi⟩ := (hN x z).mp hz
    apply nonzero_of_unique ((hfs _).mpr (Or.inl hi))
    intro j hj
    by_contra hc
    rcases (hfs _).mp hc with hx' | hy'
    · exact hj (flip_injective z (hx'.trans hi.symm))
    · exact hn ((hN y z).mpr ⟨j, hy'⟩)
  have hy (z : Q 5) (hz : z ∈ neighbors y) (hn : z ∉ neighbors x) : freeTwist f z ≠ 0 := by
    obtain ⟨i, hi⟩ := (hN y z).mp hz
    apply nonzero_of_unique ((hfs _).mpr (Or.inr hi))
    intro j hj
    by_contra hc
    rcases (hfs _).mp hc with hx' | hy'
    · exact hn ((hN x z).mpr ⟨j, hx'⟩)
    · exact hj (flip_injective z (hy'.trans hi.symm))
  let T := (neighbors x \ neighbors y) ∪ (neighbors y \ neighbors x)
  have hsub : T ⊆ univ.filter (fun z => freeTwist f z ≠ 0) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with h | h
    · exact hx z (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    · exact hy z (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have hleft := card_inter_add_card_sdiff (neighbors x) (neighbors y)
  have hright := card_inter_add_card_sdiff (neighbors y) (neighbors x)
  rw [card_neighbors] at hleft hright
  rw [inter_comm] at hright
  have hdis : Disjoint (neighbors x \ neighbors y) (neighbors y \ neighbors x) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have h₂ := common_neighbors_le_two hxy
  have hT : 6 ≤ T.card := by
    change 6 ≤ ((neighbors x \ neighbors y) ∪ (neighbors y \ neighbors x)).card
    rw [card_union_of_disjoint hdis]
    omega
  exact hT.trans (card_le_card hsub)

end Q9FreeTwistPair
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
