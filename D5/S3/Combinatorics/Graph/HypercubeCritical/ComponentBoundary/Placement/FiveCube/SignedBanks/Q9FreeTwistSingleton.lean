/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FreeTwistSingleton
   generality: G
   mirror-B: none(waiver:covered-by-q9-opposite-mixed-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A singleton spreads to its five neighbours under the free twist. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

/-! The signed free twist spreads a singleton over its five coordinate neighbours. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ModThreeTransverseCompression

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip_adj)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (flip_injective)
open Q9IsotropicHuang (flipSign)
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private freeAction_apply freeSignAction_apply freeSignAction_square from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

/-- The free twist sends singleton support to the full one-flip neighbourhood. -/
theorem freeTwist_support_of_singleton {f : Q 5 → ZMod 3} {x : Q 5}
    (hf : (univ.filter fun u => f u ≠ 0) = {x}) :
    (univ.filter fun u => freeTwist f u ≠ 0) = univ.image (flip x) := by
  have hsupport (u : Q 5) : f u ≠ 0 ↔ u = x := by
    have hmem : u ∈ (univ.filter fun v => f v ≠ 0) ↔ u ∈ ({x} : Finset (Q 5)) := by
      rw [hf]
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using hmem
  have hx : freeSignAction f x ≠ 0 := by
    intro hz
    have he := congrFun (freeSignAction_square f) x
    rw [freeSignAction_apply (freeSignAction f) x, hz, mul_zero] at he
    exact ((hsupport x).mpr rfl) he.symm
  have hzero (u : Q 5) (i : Fin 5) (hi : flip u i ≠ x) :
      (flipSign i u : ZMod 3) * freeSignAction f (flip u i) = 0 := by
    have hz : f (flip u i) = 0 := by
      by_contra hn
      exact hi ((hsupport _).mp hn)
    simp only [freeSignAction_apply, hz, mul_zero]
  ext u
  simp only [mem_filter, mem_image, mem_univ, true_and]
  rw [freeTwist, Module.End.mul_apply, freeAction_apply]
  by_cases h : ∃ i : Fin 5, flip u i = x
  · obtain ⟨i, hi⟩ := h
    have hsq : flipSign i u ^ 2 = 1 := by
      apply Int.cast_injective (α := ℝ)
      simpa only [Int.cast_pow, flipSign_cast, Int.cast_one] using
        (SupportedEigenSaturation.matrix_sq_of_adj (flip_adj u i))
    have hcast : (flipSign i u : ZMod 3) ^ 2 = 1 := by
      rw [← Int.cast_pow, hsq, Int.cast_one]
    have hsign : (flipSign i u : ZMod 3) ≠ 0 := by
      intro hz
      simp [hz] at hcast
    rw [sum_eq_single i]
    · refine iff_of_true (mul_ne_zero hsign (by simpa only [hi] using hx)) ⟨i, ?_⟩
      rw [← hi, BalancedCriticalSpectrum.flip_flip]
    · intro j _ hji
      exact hzero u j (fun hj => hji (flip_injective u (hj.trans hi.symm)))
    · intro hnot
      exact (hnot (mem_univ i)).elim
  · rw [sum_eq_zero (fun i _ => hzero u i (fun hi => h ⟨i, hi⟩))]
    refine iff_of_false (by simp) ?_
    rintro ⟨i, hi⟩
    exact h ⟨i, by rw [← hi, BalancedCriticalSpectrum.flip_flip]⟩

/-- The five coordinate flips are distinct. -/
theorem freeTwist_support_card_of_singleton {f : Q 5 → ZMod 3} {x : Q 5}
    (hf : (univ.filter fun u => f u ≠ 0) = {x}) :
    (univ.filter fun u => freeTwist f u ≠ 0).card = 5 := by
  rw [freeTwist_support_of_singleton hf, card_image_of_injective _ (flip_injective x),
    card_univ, Fintype.card_fin]

end Q9ModThreeTransverseCompression
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
