import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset

namespace DyadicSingleFrequencyDraft

private theorem norm_geometric_block {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1)
    (hz₁ : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ range N, c * z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [← mul_sum, norm_mul, hc, one_mul, geom_sum_eq hz₁, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by simp [norm_pow, hz, one_pow]; norm_num

private theorem re_geometric_block {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1)
    (hz₁ : z ≠ 1) (N : ℕ) :
    |∑ j ∈ range N, (c * z ^ j).re| ≤ 2 / ‖z - 1‖ := by
  have hsum := map_sum Complex.reCLM (fun j : ℕ => c * z ^ j) (range N)
  change (∑ j ∈ range N, c * z ^ j).re =
    ∑ j ∈ range N, (c * z ^ j).re at hsum
  rw [← hsum]
  exact (Complex.abs_re_le_norm _).trans (norm_geometric_block hz hc hz₁ N)

private theorem re_square_formula (z : ℂ) (hz : ‖z‖ = 1) :
    2 * z.re ^ 2 = 1 + (z ^ 2).re := by
  have hn := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz] at hn
  have hs : (z ^ 2).re = z.re * z.re - z.im * z.im := by
    rw [pow_two, Complex.mul_re]
  rw [hs]
  nlinarith only [hn]

/-- One block length works for every initial unit phase and both signs. -/
theorem exists_uniform_two_sign_block {z : ℂ} (hz : ‖z‖ = 1) (hnr : z ^ 2 ≠ 1) :
    ∃ N : ℕ, ∀ c : ℂ, ‖c‖ = 1 →
      (∃ j < N, (1 / 8 : ℝ) < (c * z ^ j).re) ∧
      (∃ j < N, (c * z ^ j).re < -(1 / 8 : ℝ)) := by
  have hz₁ : z ≠ 1 := by
    intro he
    exact hnr (by simp [he])
  let C₁ : ℝ := 2 / ‖z - 1‖
  let C₂ : ℝ := 2 / ‖z ^ 2 - 1‖
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C₁ + 2 * C₂)
  have hpos (c : ℂ) (hc : ‖c‖ = 1) : ∃ j < N, (1 / 8 : ℝ) < (c * z ^ j).re := by
    by_contra! hnone
    let x (j : ℕ) := (c * z ^ j).re
    let y (j : ℕ) := (c ^ 2 * (z ^ 2) ^ j).re
    have hm₁ : |∑ j ∈ range N, x j| ≤ C₁ := re_geometric_block hz hc hz₁ N
    have hm₂ : |∑ j ∈ range N, y j| ≤ C₂ := by
      apply re_geometric_block _ _ hnr N
      · simp [norm_pow, hz]
      · simp [norm_pow, hc]
    have hp (j : ℕ) (hj : j ∈ range N) : 1 + y j ≤ (1 / 2 : ℝ) - 2 * x j := by
      have hnorm : ‖c * z ^ j‖ = 1 := by simp [norm_pow, hc, hz]
      have hx : |x j| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hnorm
      have hsq : (x j) ^ 2 ≤ |x j| := by
        rw [← sq_abs (x j)]
        nlinarith only [hx, abs_nonneg (x j),
          mul_nonneg (abs_nonneg (x j)) (sub_nonneg.mpr hx)]
      have hlinear : |x j| ≤ (1 / 4 : ℝ) - x j := by
        apply abs_le.mpr
        exact ⟨by linarith, by linarith [hnone j (mem_range.mp hj)]⟩
      have hid : 2 * (x j) ^ 2 = 1 + y j := by
        have hpowers : (z ^ j) ^ 2 = (z ^ 2) ^ j := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
        have h := re_square_formula (c * z ^ j) hnorm
        simpa only [x, y, mul_pow, hpowers] using h
      linarith
    have hsum := sum_le_sum hp
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum,
      card_range, nsmul_eq_mul, mul_one] at hsum
    have hlow₁ := (abs_le.mp hm₁).1
    have hlow₂ := (abs_le.mp hm₂).1
    linarith only [hN, hsum, hlow₁, hlow₂]
  refine ⟨N, fun c hc => ⟨hpos c hc, ?_⟩⟩
  obtain ⟨j, hj, hre⟩ := hpos (-c) (by simpa only [norm_neg] using hc)
  refine ⟨j, hj, ?_⟩
  simp only [neg_mul, Complex.neg_re] at hre
  linarith only [hre]

end DyadicSingleFrequencyDraft
