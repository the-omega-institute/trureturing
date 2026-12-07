/- GID: D5/S3/Quantum/Measurement/Dephasing/PinchingEnsembleRoof
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PinchingEnsembleRoof
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp quadratic expectation bounds for unit-vector ensembles with a fixed mean. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators RealInnerProductSpace

namespace D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof

universe uE uF uI

variable {ι : Type uI} {E : Type uE} {F : Type uF} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem weighted_shifted_norm (w : ι → ℝ) (v : ι → E) (c : E)
    (hweight : ∑ i, w i = 1) (hcenter : ∑ i, w i • v i = 0) :
    (∑ i, w i * ‖v i + c‖ ^ 2) = ‖c‖ ^ 2 + ∑ i, w i * ‖v i‖ ^ 2 := by
  have hcross : (∑ i, w i * ⟪v i, c⟫) = 0 := by
    simp only [← real_inner_smul_left, ← sum_inner, hcenter, inner_zero_left]
  calc
    (∑ i, w i * ‖v i + c‖ ^ 2) =
        ∑ i, (w i * ‖v i‖ ^ 2 + 2 * (w i * ⟪v i, c⟫) + w i * ‖c‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_add_sq_real]
      ring
    _ = ‖c‖ ^ 2 + ∑ i, w i * ‖v i‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hcross, hweight]
      ring

/-- The extreme squared Rayleigh bounds control the variation of an affine quadratic
over every finite ensemble of unit vectors at the same mean. -/
private theorem bounds (A : E →ₗ[ℝ] F) (b : F) (r : E) (w : ι → ℝ) (u : ι → E)
    (lo hi : ℝ) (hw : ∀ i, 0 ≤ w i) (hweight : ∑ i, w i = 1)
    (hunit : ∀ i, ‖u i‖ = 1) (hmean : ∑ i, w i • u i = r)
    (hlower : ∀ v, lo * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2)
    (hupper : ∀ v, ‖A v‖ ^ 2 ≤ hi * ‖v‖ ^ 2) :
    ‖A r + b‖ ^ 2 + lo * (1 - ‖r‖ ^ 2) ≤ ∑ i, w i * ‖A (u i) + b‖ ^ 2 ∧
    (∑ i, w i * ‖A (u i) + b‖ ^ 2) ≤ ‖A r + b‖ ^ 2 + hi * (1 - ‖r‖ ^ 2) := by
  have hcenter : ∑ i, w i • (u i - r) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmean, hweight,
      one_smul, sub_self]
  have hAcenter : ∑ i, w i • A (u i - r) = 0 := by
    simp only [← map_smul, ← map_sum, hcenter, map_zero]
  have ht : (∑ i, w i * ‖u i - r‖ ^ 2) = 1 - ‖r‖ ^ 2 := by
    have hbase := weighted_shifted_norm w (fun i => u i - r) r hweight hcenter
    simp only [sub_add_cancel, hunit, one_pow, mul_one, hweight] at hbase
    linarith only [hbase]
  have hφ : (∑ i, w i * ‖A (u i) + b‖ ^ 2) =
      ‖A r + b‖ ^ 2 + ∑ i, w i * ‖A (u i - r)‖ ^ 2 := by
    have himage := weighted_shifted_norm w (fun i => A (u i - r)) (A r + b) hweight hAcenter
    simpa only [map_sub, ← add_assoc, sub_add_cancel] using himage
  have hleft : lo * (1 - ‖r‖ ^ 2) ≤ ∑ i, w i * ‖A (u i - r)‖ ^ 2 := by
    rw [← ht, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm lo]
    exact mul_le_mul_of_nonneg_left (hlower (u i - r)) (hw i)
  have hright : (∑ i, w i * ‖A (u i - r)‖ ^ 2) ≤ hi * (1 - ‖r‖ ^ 2) := by
    rw [← ht, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (hupper (u i - r)) (hw i)
  rw [hφ]
  exact ⟨add_le_add_right hleft _, add_le_add_right hright _⟩

/-- The line through an interior point in a unit direction gives a two-state ensemble
whose quadratic expectation attains the directional coefficient. -/
private theorem chord_attainment (A : E →ₗ[ℝ] F) (b : F) (r n : E)
    (hr : ‖r‖ < 1) (hn : ‖n‖ = 1) :
    ∃ u v : E, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      w • u + (1 - w) • v = r ∧
      w * ‖A u + b‖ ^ 2 + (1 - w) * ‖A v + b‖ ^ 2 =
        ‖A r + b‖ ^ 2 + (1 - ‖r‖ ^ 2) * ‖A n‖ ^ 2 := by
  let d := ⟪r, n⟫
  have hr2 : ‖r‖ ^ 2 < 1 := by nlinarith [norm_nonneg r]
  let s := Real.sqrt (d ^ 2 + 1 - ‖r‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith [sq_nonneg d])
  have hs2 : s ^ 2 = d ^ 2 + 1 - ‖r‖ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg d])
  have hsd : |d| < s := by
    apply (sq_lt_sq₀ (abs_nonneg _) hs.le).1
    rw [sq_abs]
    linarith
  let w := (s + d) / (2 * s)
  let p := s - d
  let q := -s - d
  have hdp := abs_lt.mp hsd
  have hw : 0 ≤ w := div_nonneg (by linarith) (by positivity)
  have hw' : w ≤ 1 := (div_le_one (by positivity : 0 < 2 * s)).2 (by linarith)
  have hbal : w * p + (1 - w) * q = 0 := by
    dsimp [w, p, q]
    field_simp [hs.ne']
    ring
  have hvar : w * p ^ 2 + (1 - w) * q ^ 2 = 1 - ‖r‖ ^ 2 := by
    calc
      _ = s ^ 2 - d ^ 2 := by
        dsimp [w, p, q]
        field_simp [hs.ne']
        ring
      _ = _ := by linarith
  have hend (t : ℝ) (ht : (t + d) ^ 2 = s ^ 2) : ‖r + t • n‖ = 1 := by
    have hformula := norm_add_sq_real r (t • n)
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right] at hformula
    have hsq : ‖r + t • n‖ ^ 2 = 1 := by
      change ‖r + t • n‖ ^ 2 = ‖r‖ ^ 2 + 2 * (t * d) + t ^ 2 at hformula
      nlinarith only [hformula, hs2, ht]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp (by simpa using hsq)
  refine ⟨r + p • n, r + q • n, w, hw, hw', hend p (by dsimp [p]; ring),
    hend q (by dsimp [q]; ring), ?_, ?_⟩
  · calc
      _ = (w + (1 - w)) • r + (w * p + (1 - w) * q) • n := by
        simp only [smul_add, smul_smul, add_smul]
        abel
      _ = r := by rw [hbal, zero_smul, add_zero, add_sub_cancel]; simp
  · have hexpand (t : ℝ) :
        ‖A (r + t • n) + b‖ ^ 2 = ‖A r + b‖ ^ 2 +
          2 * t * ⟪A r + b, A n⟫ + t ^ 2 * ‖A n‖ ^ 2 := by
      rw [map_add, map_smul, show A r + t • A n + b = A r + b + t • A n by abel,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hexpand p, hexpand q]
    calc
      _ = ‖A r + b‖ ^ 2 + 2 * (w * p + (1 - w) * q) * ⟪A r + b, A n⟫ +
        (w * p ^ 2 + (1 - w) * q ^ 2) * ‖A n‖ ^ 2 := by ring
      _ = _ := by rw [hbal, hvar]; ring


/-- Rayleigh bounds control every ensemble of unit vectors at a fixed mean.
For an interior mean, a two-state chord attains the coefficient of any unit direction. -/
theorem classification (A : E →ₗ[ℝ] F) (b : F) (r : E) (lo hi : ℝ)
    (hlower : ∀ y, lo * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2)
    (hupper : ∀ y, ‖A y‖ ^ 2 ≤ hi * ‖y‖ ^ 2) :
    (∀ {κ : Type uI} [Fintype κ] (w : κ → ℝ) (u : κ → E),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, ‖u i‖ = 1) → (∑ i, w i • u i = r) →
      (‖A r + b‖ ^ 2 + lo * (1 - ‖r‖ ^ 2) ≤ ∑ i, w i * ‖A (u i) + b‖ ^ 2) ∧
      ((∑ i, w i * ‖A (u i) + b‖ ^ 2) ≤ ‖A r + b‖ ^ 2 + hi * (1 - ‖r‖ ^ 2))) ∧
    (‖r‖ < 1 → ∀ n : E, ‖n‖ = 1 →
      ∃ u v : E, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        w • u + (1 - w) • v = r ∧
        w * ‖A u + b‖ ^ 2 + (1 - w) * ‖A v + b‖ ^ 2 =
          ‖A r + b‖ ^ 2 + (1 - ‖r‖ ^ 2) * ‖A n‖ ^ 2) := by
  constructor
  · intro κ _ w u hw hweight hunit hmean
    exact bounds A b r w u lo hi hw hweight hunit hmean hlower hupper
  · intro hr n hn
    exact chord_attainment A b r n hr hn

end D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof
