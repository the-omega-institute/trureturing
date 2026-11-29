/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Band
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quartic majorant deficit controls the weighted mass outside a centered band. -/
import OmegaBuild.Commands
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem band_pointwise {s h c t : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hhs : h ≤ s) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    c * h ^ 2 * (1 - t ^ 2 -
      (if |t - s| ≤ h then 1 - (s - h) ^ 2 else 0)) ≤
      c * (1 - t) * (t - s) ^ 2 * (t + 1 + 2 * s) := by
  have hp : 0 ≤ c * (1 - t) * (t - s) ^ 2 * (t + 1 + 2 * s) := by
    positivity
  split_ifs with hb
  · have hlo : s - h ≤ t := by
      have := (abs_le.mp hb).1
      linarith
    have hsq : (s - h) ^ 2 ≤ t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhs) (sub_nonneg.mpr hlo),
        mul_nonneg ht (sub_nonneg.mpr hlo)]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hp
  · have hdiff : h ^ 2 ≤ (t - s) ^ 2 := by
      have habs := le_of_lt (lt_of_not_ge hb)
      nlinarith [sq_abs (t - s), abs_nonneg (t - s),
        mul_nonneg (sub_nonneg.mpr habs) (add_nonneg hh (abs_nonneg (t - s)))]
    have h₁ := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hc (sub_nonneg.mpr ht'))
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t + 1 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (show t + 1 ≤ t + 1 + 2 * s by linarith)
      (show 0 ≤ c * (1 - t) * (t - s) ^ 2 by positivity)
    calc
      c * h ^ 2 * (1 - t ^ 2 - 0) = c * (1 - t) * h ^ 2 * (t + 1) := by ring
      _ ≤ c * (1 - t) * (t - s) ^ 2 * (t + 1) := h₂
      _ ≤ _ := h₃

/-- The centered band deficit estimate, for any finite nonnegative pair measure.
The second weight bound is the ordered band weight bound furnished by clique exclusion.
The quartic loss controls both the second-moment deficit and the loss of total mass. -/
theorem band_gap_of_weight_bound {I : Type*} [Fintype I]
    (ν : I → ℝ) (t : I → I → ℝ) {s h c A d m : ℝ}
    (hν : ∀ i, 0 ≤ ν i) (ht : ∀ i j, 0 ≤ t i j ∧ t i j ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hhs : h ≤ s)
    (hc : 0 ≤ c) (hm : 1 ≤ m)
    (hA : c * h ^ 2 ≤ A)
    (h0 : (∑ i, ν i) ^ 2 ≤ d)
    (h2 : (∑ i, ∑ j, ν i * ν j * (t i j) ^ 2) ≤ 1)
    (hband : (∑ i, ∑ j, if |t i j - s| ≤ h then ν i * ν j else 0) ≤
      (1 - 1 / m) * (∑ i, ν i) ^ 2) :
    c * h ^ 2 * (d * (1 - (1 - 1 / m) * (1 - (s - h) ^ 2)) - 1) ≤
      A * (d - (∑ i, ν i) ^ 2) +
      ∑ i, ∑ j, ν i * ν j *
        (c * (1 - t i j) * (t i j - s) ^ 2 * (t i j + 1 + 2 * s)) := by
  classical
  let T : ℝ := (∑ i, ν i) ^ 2
  let U : ℝ := ∑ i, ∑ j, ν i * ν j * (t i j) ^ 2
  let E : ℝ := ∑ i, ∑ j, if |t i j - s| ≤ h then ν i * ν j else 0
  let R : ℝ := 1 - (1 - 1 / m) * (1 - (s - h) ^ 2)
  have hcoef : 0 ≤ 1 - (s - h) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ s-h by linarith) (show 0 ≤ 1-(s-h) by linarith)]
  have hscale : 0 ≤ c * h ^ 2 := by positivity
  have hR : R ≤ 1 := by
    unfold R
    have hm0 : 0 < m := by linarith
    have hdiv : 1 / m ≤ 1 := (div_le_iff₀ hm0).2 (by simpa)
    linarith [mul_nonneg (sub_nonneg.mpr hdiv) hcoef]
  have hmass : (∑ i, ∑ j, ν i * ν j) = T := by
    unfold T
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum : c * h ^ 2 * (T - U - (1 - (s-h)^2) * E) ≤
      ∑ i, ∑ j, ν i * ν j *
        (c * (1 - t i j) * (t i j - s) ^ 2 * (t i j + 1 + 2 * s)) := by
    calc
      _ = ∑ i, ∑ j, ν i * ν j * (c * h ^ 2 * (1 - (t i j)^2 -
        (if |t i j - s| ≤ h then 1 - (s-h)^2 else 0))) := by
          unfold U E
          rw [← hmass]
          simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_one]
          simp only [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (band_pointwise hs hh hhs hc (ht i j).1 (ht i j).2)
          (mul_nonneg (hν i) (hν j))
  have hE : E ≤ (1 - 1 / m) * T := hband
  have hU : U ≤ 1 := h2
  have hlower := mul_le_mul_of_nonneg_left
    (show R * T - 1 ≤ T - U - (1 - (s-h)^2) * E by
      unfold R
      nlinarith [mul_le_mul_of_nonneg_left hE hcoef]) hscale
  have hAR : c * h ^ 2 * R ≤ A := by
    exact (mul_le_mul_of_nonneg_left hR hscale).trans (by simpa using hA)
  have hDT : 0 ≤ d - T := sub_nonneg.mpr h0
  calc
    c * h ^ 2 * (d * R - 1) =
        c * h ^ 2 * R * (d - T) + c * h ^ 2 * (R * T - 1) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hAR hDT) (hlower.trans hsum)

end KLLChordalGap
