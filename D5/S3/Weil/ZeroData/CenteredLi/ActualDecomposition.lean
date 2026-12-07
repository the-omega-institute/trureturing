/- GID: D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/ActualDecomposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual canonical Li differences split into a zero packet, smooth head and discrepancy tail. -/

import D5.S3.Weil.ZeroData.CenteredLi.Drift
import D5.S3.Weil.ZeroData.CenteredLi.Decomposition
import D5.S3.Weil.ZeroData.CenteredLi.Error
import D5.S3.Weil.ZeroData.CumulativeRvmError
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.CumulativeRvmError

lemma abs_kernel_le_fixed_mode (n : ℕ) (t : ℝ) :
    |kernel n t| ≤ (2 * (n : ℝ) + 1) / cayleyDenom t := by
  have hsum : |∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * theta t)| ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, |Real.cos (((k + 1 : ℕ) : ℝ) * theta t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => Real.abs_cos_le_one _)
      _ = (n : ℝ) := by simp
  have hprod : |cayleyDenom t * kernel n t| ≤ 2 * (n : ℝ) + 1 := by
    rw [cayleyDenom_mul_kernel]
    calc
      _ ≤ |(1 : ℝ)| + |2 *
          ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * theta t)| :=
        abs_add_le _ _
      _ ≤ 2 * (n : ℝ) + 1 := by
        simp only [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  rw [abs_mul, abs_of_pos (cayleyDenom_pos t)] at hprod
  apply (le_div_iff₀ (cayleyDenom_pos t)).mpr
  nlinarith

lemma error_kernel_power_bound (S : Spectrum) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hE : |error S t| ≤ C * t ^ (1 / 8 : ℝ)) (n : ℕ) :
    |error S t * kernel n t| ≤ (C * (2 * (n : ℝ) + 1)) * t ^ (-15 / 8 : ℝ) := by
  have hd : t ^ 2 ≤ cayleyDenom t := by dsimp [cayleyDenom]; linarith
  have hK : |kernel n t| ≤ (2 * (n : ℝ) + 1) / t ^ 2 :=
    (abs_kernel_le_fixed_mode n t).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) hd)
  calc
    |error S t * kernel n t| = |error S t| * |kernel n t| := abs_mul _ _
    _ ≤ (C * t ^ (1 / 8 : ℝ)) * ((2 * (n : ℝ) + 1) / t ^ 2) :=
      mul_le_mul hE hK (abs_nonneg _) (by positivity)
    _ = (C * (2 * (n : ℝ) + 1)) * (t ^ (1 / 8 : ℝ) / t ^ 2) := by ring
    _ = _ := by
      rw [← Real.rpow_sub_natCast ht.ne']
      norm_num

lemma error_kernel_tendsto_zero (S : Spectrum) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ᶠ t : ℝ in atTop, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) (n : ℕ) :
    Tendsto (fun t : ℝ => error S t * kernel n t) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t ^ (-15 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 15 / 8 by norm_num))
  have hzero : Tendsto
      (fun t : ℝ => (C * (2 * (n : ℝ) + 1)) * t ^ (-15 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (C * (2 * (n : ℝ) + 1))
  apply squeeze_zero_norm' _ hzero
  filter_upwards [hE, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  simpa only [Real.norm_eq_abs] using error_kernel_power_bound S hC ht0 ht n

lemma error_kernel_deriv_integrable (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) (n : ℕ) :
    IntegrableOn (fun t => error S t * deriv (kernel n) t) (Ioi U) := by
  have hF := discrepancy_amplitude_integrable S hC hU hE n
  have hG := phase_amplitude_integrable S hC hU hE n
  apply ((hF.re.const_mul 2).add (hG.re.const_mul (2 * (n : ℝ)))).congr
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t _ => (error_mul_kernel_fourier_derivative S n t).symm)

lemma actual_error_eventually_power_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      |error (zetaSpectrum hRH) t| ≤ C * t ^ (1 / 8 : ℝ) := by
  obtain ⟨U, D, hU, hD, hE⟩ := cumulative_rvm_error
  have hlog : ∀ᶠ t : ℝ in atTop,
      |error (zetaSpectrum hRH) t| ≤ D * Real.log (t + 2) ^ 2 := by
    filter_upwards [eventually_ge_atTop U] with t ht
    have ht0 : 0 < t := by linarith
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hlogcmp : Real.log t ≤ Real.log (t + 2) :=
      Real.log_le_log ht0 (by linarith)
    have hcount : |error (zetaSpectrum hRH) t| ≤ D * Real.log t ^ 2 := by
      simpa only [error, zetaSpectrum_N, Zeta23.zetaZeroConfig_N, mainTerm,
        div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, one_mul] using hE t ht
    exact hcount.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogt hlogcmp 2) hD)
  exact ⟨4 * D, by positivity, logarithmic_error_eventually_power_bound _ hD hlog⟩

theorem actual_centered_decomposition (hRH : RiemannHypothesis) :
    ∃ H : ℝ, 0 < H ∧ ∀ U : ℝ, H ≤ U → ∀ n : ℕ,
      centered n = packet (zetaSpectrum hRH) U n - smoothHead U n +
        remainder (zetaSpectrum hRH) U n + drift n := by
  obtain ⟨C, hC, hE⟩ := actual_error_eventually_power_bound hRH
  obtain ⟨A, hA⟩ := eventually_atTop.mp hE
  let H := max A 1
  have hH : 0 < H := zero_lt_one.trans_le (le_max_right A 1)
  refine ⟨H, hH, ?_⟩
  intro U hHU n
  have hU : 0 < U := hH.trans_le hHU
  have hEU : ∀ t ∈ Ioi U,
      |error (zetaSpectrum hRH) t| ≤ C * t ^ (1 / 8 : ℝ) := by
    intro t ht
    exact hA t (((le_max_left A 1).trans hHU).trans ht.le)
  exact actual_decomposition_of_limits hRH n hU
    (error_kernel_tendsto_zero _ hC hE n)
    (error_kernel_deriv_integrable _ hC hU hEU n) (smoothHead_tendsto n)

end D5.S3.Weil.ZeroData.CenteredLi
