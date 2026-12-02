/- GID: D5/S3/Weil/ZeroData/CenteredLi/Centering
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Centering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The harmonic centering discrepancy has vanishing discrete square mean. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

noncomputable section

open Filter
open scoped Topology BigOperators

namespace D5.S3.Weil.ZeroData.CenteredLi

theorem drift_tendsto_zero : Tendsto drift atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    omega
  have hmod : Tendsto (fun n : ℕ => ((n % 2 : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right
        (show ((n % 2 : ℕ) : ℝ) ≤ 1 by
          exact_mod_cast (show n % 2 ≤ 1 by omega))
        (Nat.cast_nonneg _))
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hdiv
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n / 2 : ℕ) : ℝ))
      atTop (𝓝 2) := by
    have hh : Tendsto (fun n : ℕ => 2 + ((n % 2 : ℕ) : ℝ) /
        ((n / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
      simpa using hmod.const_add 2
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hfloor : ((n / 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n / 2 ≠ 0 by omega)
    have hid : ((n % 2 : ℕ) : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n 2
    field_simp [hfloor]
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n - Real.log ((n / 2 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    have hh := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    change Real.log ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) =
      Real.log (n : ℝ) - Real.log ((n / 2 : ℕ) : ℝ)
    rw [Real.log_div (by exact_mod_cast (show n ≠ 0 by omega))
      (by exact_mod_cast (show n / 2 ≠ 0 by omega))]
  have hh := (((Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp hdiv)).add hlog).sub
      (tendsto_const_nhds (x := Real.log 2))).div_const 2
  simp only [sub_self, zero_add, zero_div] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun n => by
    dsimp [drift, Function.comp_def]
    ring)

theorem meanNorm_tendsto_zero_of_tendsto {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (meanNorm f) atTop (𝓝 0) := by
  have hs : Tendsto (meanSquare f) atTop (𝓝 0) := by
    have h := (hf.pow 2).cesaro
    change Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, f n ^ 2) atTop (𝓝 (0 ^ 2)) at h
    norm_num only [zero_pow] at h
    change Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n ^ 2) / (N : ℝ))
      atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hh : Tendsto (fun N => Real.sqrt (meanSquare f N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  apply hh.congr'
  filter_upwards [] with N
  rw [← meanNorm_sq, Real.sqrt_sq (meanNorm_nonneg f N)]

theorem drift_meanNorm_tendsto_zero : Tendsto (meanNorm drift) atTop (𝓝 0) :=
  meanNorm_tendsto_zero_of_tendsto drift_tendsto_zero

end D5.S3.Weil.ZeroData.CenteredLi
