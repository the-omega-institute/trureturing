/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9MixedParityPlane
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The split-parity plane and the free twist force a singleton profile. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistPair

/-! A three-bank plane with parities split two plus one forces a singleton
in one of the opposing synchronized fields. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9MixedParityPlane

open Finset
open BalancedCriticalSpectrum (Q)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_support_card_of_singleton)
open Q9FreeTwistPair (six_le_freeTwist_support_of_pair)
open private card_le_two_of_common_distances from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisFibreCapacity

local notation "𝔽₃" => ZMod 3

private def sites (f : Q 5 → 𝔽₃) : Finset (Q 5) := univ.filter fun x => f x ≠ 0

private theorem mem_sites {f : Q 5 → 𝔽₃} {x : Q 5} : x ∈ sites f ↔ f x ≠ 0 := by
  simp [sites]

open Classical in
private theorem common_shell_le_two {A T : Finset (Q 5)} (hA : 2 ≤ A.card)
    (hcross : ∀ u ∈ A, ∀ v ∈ T, hammingDist u v = 4) : T.card ≤ 2 := by
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < A.card)
  have hdel : (A.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
  obtain ⟨v, hv⟩ := hdel
  exact card_le_two_of_common_distances (mem_erase.mp hv).1.symm
    (fun z hz => by rw [hcross u hu z hz])
    (fun z hz => by rw [hcross v (mem_erase.mp hv).2 z hz])

open Classical in
private theorem five_le_twisted_small_support {f : Q 5 → 𝔽₃}
    (hf : (sites f).Nonempty) (h : (sites f).card ≤ 2) :
    5 ≤ (sites (freeTwist f)).card := by
  have hpos := card_pos.mpr hf
  rcases (show (sites f).card = 1 ∨ (sites f).card = 2 by omega) with h₁ | h₂
  · obtain ⟨u, hu⟩ := card_eq_one.mp h₁
    exact (freeTwist_support_card_of_singleton hu).ge
  · obtain ⟨u, v, huv, he⟩ := card_eq_two.mp h₂
    exact (by decide : 5 ≤ 6).trans (six_le_freeTwist_support_of_pair huv he)

open Classical in
/-- Suppose two fields on the repeated parity use the same opposing support.
The remaining field's twist lies in the sum of the two repeated-parity fields.
The distance-four cuts then force one of the two opposing supports to be
a singleton. -/
theorem opposing_singleton_of_split_plane {R S B₁ B₂ B₃ : Q 5 → 𝔽₃}
    (hR : (sites R).Nonempty) (hS : (sites S).Nonempty) (hB : (sites B₃).Nonempty)
    (hSame : ∀ u ∈ sites R, ∀ v ∈ sites B₁ ∪ sites B₂, hammingDist u v = 4)
    (hOther : ∀ u ∈ sites S, ∀ v ∈ sites B₃, hammingDist u v = 4)
    {a d e : 𝔽₃} (he : e ≠ 0)
    (hplane : ∀ v, a * B₁ v + d * B₂ v = e * freeTwist B₃ v) :
    (sites R).card = 1 ∨ (sites S).card = 1 := by
  by_contra! hn
  have hr := card_pos.mpr hR
  have hs := card_pos.mpr hS
  have hb₃ := common_shell_le_two (by omega : 2 ≤ (sites S).card) hOther
  have hb₁₂ := common_shell_le_two (by omega : 2 ≤ (sites R).card) hSame
  have hsub : sites (freeTwist B₃) ⊆ sites B₁ ∪ sites B₂ := by
    intro v hv
    by_contra h
    have h₁ : B₁ v = 0 := by
      by_contra hn
      exact h (mem_union_left _ (mem_sites.mpr hn))
    have h₂ : B₂ v = 0 := by
      by_contra hn
      exact h (mem_union_right _ (mem_sites.mpr hn))
    have hz := (hplane v).symm
    rw [h₁, h₂, mul_zero, mul_zero, add_zero] at hz
    exact (mul_ne_zero he (mem_sites.mp hv)) hz
  have hUpper := (card_le_card hsub).trans hb₁₂
  have hLower := five_le_twisted_small_support hB hb₃
  omega

end Q9MixedParityPlane
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
