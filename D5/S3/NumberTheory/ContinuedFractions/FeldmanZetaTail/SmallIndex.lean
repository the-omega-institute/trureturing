/- GID: D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/SmallIndex
   generality: I
   mirror-B: D5/B/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/SmallIndex
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The first-index rational window for Feldman's third complete quotient. -/

import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Feldman's first-index complete quotient

Removing the terms at indices two through five reduces the first-index estimate to the
general half-tail bounds. The resulting rational interval is the image of
the complete quotients between one and two under the squared Möbius map.
-/

namespace D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail

private theorem halfTail_one_eq_sum_add_halfTail_five :
    halfTail 1 = (1 / (2 : ℝ) ^ 3 + 1 / 3 ^ 3 + 1 / 4 ^ 3 + 1 / 5 ^ 3) / 2 + halfTail 5 := by
  let f (j : ℕ) : ℝ := 1 / (j : ℝ) ^ 3
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))
  have hs : Summable (fun j : ℕ ↦ f (j + 2)) := (summable_nat_add_iff 2).2 hf
  have hOne (j : ℕ) : 1 + j + 1 = j + 2 := by omega
  have hFive (j : ℕ) : 5 + j + 1 = (j + 4) + 2 := by omega
  unfold halfTail
  simp_rw [hOne, hFive]
  change (∑' j, f (j + 2)) / 2 = _ + (∑' j, f ((j + 4) + 2)) / 2
  rw [← hs.sum_add_tsum_nat_add 4, add_div]
  norm_num [Finset.sum_range_succ, f]

/-- The first-index half-tail lies in the rational window needed below. -/
theorem small_bounds :
    (169 / 1681 : ℝ) < halfTail 1 ∧ halfTail 1 < (49 / 484 : ℝ) := by
  have h := halfTail_bounds 5 (by norm_num : 1 ≤ (5 : ℕ))
  norm_num [lower, upper] at h
  rw [halfTail_one_eq_sum_add_halfTail_five]
  constructor <;> linarith [h.1, h.2]

/-- The first-index complete quotient has the predicted floor-one window. -/
theorem small_window :
    ∃ x : ℝ, 1 < x ∧ halfTail 1 = mobSq 3 x ∧ ⌊x⌋ = (1 : ℤ) := by
  have hlo : mobSq 3 2 < halfTail 1 := by
    simpa only [show mobSq 3 2 = (169 / 1681 : ℝ) by norm_num [mobSq]] using small_bounds.1
  have hhi : halfTail 1 < mobSq 3 1 := by
    simpa only [show mobSq 3 1 = (49 / 484 : ℝ) by norm_num [mobSq]] using small_bounds.2
  have hcont : ContinuousOn (mobSq 3) (Set.Icc 1 2) := by
    unfold mobSq
    have hn : Continuous fun x : ℝ ↦ 1 + 2 * 3 * x := by fun_prop
    have hd : Continuous fun x : ℝ ↦ 3 + (2 * 3 ^ 2 + 1) * x := by fun_prop
    refine (hn.continuousOn.div hd.continuousOn ?_).pow 2
    intro x hx
    have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1).trans hx.1
    positivity
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    hcont (show halfTail 1 ∈ Set.Icc (mobSq 3 2) (mobSq 3 1) from ⟨hlo.le, hhi.le⟩)
  have hx_one : 1 < x := lt_of_le_of_ne hx.1 (by
    intro h
    subst x
    exact hhi.ne heq.symm)
  have hx_two : x < 2 := lt_of_le_of_ne hx.2 (by
    intro h
    subst x
    exact hlo.ne heq)
  refine ⟨x, hx_one, heq.symm, Int.floor_eq_iff.mpr ?_⟩
  norm_num
  exact ⟨hx.1, hx_two⟩

end D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
