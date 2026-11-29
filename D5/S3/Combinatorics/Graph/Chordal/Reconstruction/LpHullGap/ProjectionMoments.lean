/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionMoments
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate moment interpolation and a strict comparison from two sign bounds. -/

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Interpolation for the sign-projection bound -/

namespace SimpleGraph.LpHullGap

open scoped BigOperators

/-- Interpolate a finite positive moment between its first and second moments. -/
theorem coordinate_moment_interpolation {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∑ i, x i ^ p ≤ (∑ i, x i) ^ (2 - p) * (∑ i, x i ^ 2) ^ (p - 1) := by
  classical
  let L := ∑ i, x i
  let T := ∑ i, x i ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hx i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hL with hz | hpos
  · have hzero : ∀ i, x i = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hx i)
      intro i
      exact h.mp hz.symm i (Finset.mem_univ i)
    simp only [hzero, Real.zero_rpow (by linarith : p ≠ 0), Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have hsum : ∑ i, x i / L = 1 := by
    rw [← Finset.sum_div, div_self hpos.ne']
  have hj := (Real.concaveOn_rpow (p := p - 1) (by linarith) (by linarith)).le_map_sum
    (t := Finset.univ) (w := fun i => x i / L) (p := x)
    (fun i _ => div_nonneg (hx i) hL) hsum (fun i _ => hx i)
  change (∑ i, (x i / L) * x i ^ (p - 1)) ≤ (∑ i, (x i / L) * x i) ^ (p - 1) at hj
  have hl : ∑ i, (x i / L) * x i ^ (p - 1) = (∑ i, x i ^ p) / L := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hx i) with hi | hi
    · simp [← hi, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [div_mul_eq_mul_div]
      congr 1
      convert (Real.rpow_add hi 1 (p - 1)).symm using 1 <;>
        simp [show 1 + (p - 1) = p by ring]
  have hr : ∑ i, (x i / L) * x i = T / L := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div, pow_two]
  rw [hl, hr] at hj
  change ∑ i, x i ^ p ≤ L ^ (2 - p) * T ^ (p - 1)
  calc
    ∑ i, x i ^ p ≤ (T / L) ^ (p - 1) * L := (div_le_iff₀ hpos).mp hj
    _ = L ^ (2 - p) * T ^ (p - 1) := by
      rw [Real.div_rpow hT hL, div_mul_eq_mul_div, mul_comm (T ^ _),
        mul_div_right_comm]
      have hpow : L / L ^ (p - 1) = L ^ (2 - p) := by
        simpa only [Real.rpow_one, show (1 : ℝ) - (p - 1) = 2 - p by ring]
          using (Real.rpow_sub hpos 1 (p - 1)).symm
      rw [hpow]

/-- Two lower bounds for a common sign average interpolate into a powered
lower bound. -/
theorem sign_moment_interpolation {L T M A D p : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 0 ≤ M) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (h₁ : A * L ≤ M) (h₂ : D * T ≤ M ^ 2) :
    (A ^ (2 - p) * D ^ (p - 1)) * (L ^ (2 - p) * T ^ (p - 1)) ≤ M ^ p := by
  have h₁' := Real.rpow_le_rpow (mul_nonneg hA hL) h₁ (show 0 ≤ 2 - p by linarith)
  have h₂' := Real.rpow_le_rpow (mul_nonneg hD hT) h₂ (show 0 ≤ p - 1 by linarith)
  have h := mul_le_mul h₁' h₂' (Real.rpow_nonneg (mul_nonneg hD hT) _)
    (Real.rpow_nonneg hM _)
  rw [Real.mul_rpow hA hL, Real.mul_rpow hD hT,
    ← Real.rpow_natCast M 2, ← Real.rpow_mul hM, Nat.cast_ofNat, ← Real.rpow_add' hM (by linarith : 2 - p + (2 : ℝ) * (p - 1) ≠ 0),
    show 2 - p + (2 : ℝ) * (p - 1) = p by ring] at h
  exact (by ring : (A ^ (2 - p) * D ^ (p - 1)) * (L ^ (2 - p) * T ^ (p - 1)) =
    A ^ (2 - p) * L ^ (2 - p) * (D ^ (p - 1) * T ^ (p - 1))) ▸ h

/-- Strict endpoint comparisons persist under the interpolation. -/
theorem strict_interpolated_comparison {A B a p : ℝ} (ha : 0 < a)
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hA : 2 * a < A) (hB : 4 * a < B) :
    2 * a ^ (1 / p) < (A ^ (2 - p) * B ^ (p - 1)) ^ (1 / p) := by
  have hp' : 0 < p := by linarith
  have hA' : 0 < A := by linarith
  have hB' : 0 < B := by linarith
  have he : (2 : ℝ) ^ p * a = (2 * a) ^ (2 - p) * (4 * a) ^ (p - 1) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ha.le]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (2 : ℝ) ^ p * a =
          (2 : ℝ) ^ ((2 - p) + 2 * (p - 1)) * a ^ ((2 - p) + (p - 1)) := by
        rw [show (2 - p) + 2 * (p - 1) = p by ring,
          show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add ha]; ring
  have hlt : (2 : ℝ) ^ p * a < A ^ (2 - p) * B ^ (p - 1) := by
    rw [he]
    rcases eq_or_lt_of_le hp with rfl | hp'
    · norm_num
      exact hA
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hA.le (show 0 ≤ 2 - p by linarith))
        (Real.rpow_nonneg (by positivity : 0 ≤ 4 * a) (p - 1))).trans_lt
        (mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow (by positivity) hB (show 0 < p - 1 by linarith))
          (Real.rpow_pos_of_pos hA' (2 - p)))
  have h := Real.rpow_lt_rpow (by positivity : 0 ≤ ((2 : ℝ) ^ p * a)) hlt
    (show 0 < 1 / p by positivity)
  rwa [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_one_div_cancel hp'.ne', Real.rpow_one] at h

end SimpleGraph.LpHullGap
