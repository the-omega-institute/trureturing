/- GID: D5/S3/Analytic/Asymptotics/MeasurementShellAveraging
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/MeasurementShellAveraging
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gaussian radial and angular integrals certify negative averaged energy for a measurement shell. -/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Static Gaussian estimate for the fixed background ray in the linearized
Fedida–Kent measurement shell model (arXiv:2611.24227v1, § IX.1). -/

open MeasureTheory Set
open scoped Interval

namespace MeasurementShellAveraging

noncomputable def gaussian (r : ℝ) : ℝ := Real.exp (-200 * r ^ 2)

noncomputable def radialMass : ℝ :=
  ∫ r in (0 : ℝ)..(1/2), r^2 * gaussian r

noncomputable def angularMass : ℝ :=
  ∫ r in (0 : ℝ)..(1/2), (1 - 2 * r) * (400 * r) ^ 2 * (r ^ 2 * gaussian r)

private theorem exp_neg_nat_le (n : ℕ) : Real.exp (- (n : ℝ)) ≤ 1 / (2 : ℝ)^n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    exact h
  rw [Real.exp_neg, ← mul_one (n : ℝ), Real.exp_nat_mul, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 _)

private theorem radialMass_bound : 1/48000 ≤ radialMass := by
  have hcont : Continuous (fun r : ℝ => r ^ 2 * gaussian r) := by
    unfold gaussian
    fun_prop
  have hquad : Continuous (fun r : ℝ => (1/2) * r^2) := by fun_prop
  have hf (r : ℝ) (hr : r ∈ Icc 0 (1/20)) : (1/2) * r^2 ≤ r^2 * gaussian r := by
    have hc : r ^ 2 ≤ (1/20 : ℝ) ^ 2 :=
      (sq_le_sq₀ hr.1 (by norm_num)).mpr hr.2
    have hg : (1/2 : ℝ) ≤ gaussian r := by
      have hh := Real.add_one_le_exp (-200 * r ^ 2)
      unfold gaussian
      nlinarith only [hh, hc]
    rw [mul_comm (1/2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hg (sq_nonneg r)
  have hsmall := intervalIntegral.integral_mono_on
    (show (0 : ℝ) ≤ 1/20 by norm_num) (hquad.intervalIntegrable (μ := volume) 0 (1/20))
    (hcont.intervalIntegrable (μ := volume) 0 (1/20)) hf
  have hquadInt : (∫ r in (0 : ℝ)..(1/20), (1/2) * r ^ 2) = 1/48000 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hquadInt] at hsmall
  have htail : 0 ≤ ∫ r in (1/20 : ℝ)..(1/2), r ^ 2 * gaussian r :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun r => by
      unfold gaussian
      positivity)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1/20))
    (hcont.intervalIntegrable (μ := volume) (1/20 : ℝ) (1/2))
  unfold radialMass
  rw [← hadd]
  linarith only [hsmall, htail]

private theorem angularMass_bound : angularMass ≤ 40000 * radialMass := by
  have hf : Continuous (fun r : ℝ => (1 - 2 * r) * (400 * r) ^ 2 * (r ^ 2 * gaussian r)) := by
    unfold gaussian
    fun_prop
  have hg : Continuous (fun r : ℝ => 40000 * (r ^ 2 * gaussian r)) := by
    unfold gaussian
    fun_prop
  unfold angularMass radialMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable 0 (1/2)) (hg.intervalIntegrable 0 (1/2))
  intro r hr
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hsq : (400 * r)^2 ≤ 40000 := by
    have hh := (sq_le_sq₀ hr.1 (by norm_num : (0:ℝ) ≤ 1/2)).mpr hr.2
    nlinarith only [hh]
  calc
    _ ≤ (400 * r)^2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hr.1])
    _ ≤ _ := hsq

/-- Uniform comparison for the specified transverse ray in the static two-packet
model, and a strict rational upper bound on a separated family. -/
theorem gaussian_measurement_shell_negative (L : ℝ) :
    let E := Real.exp (-200 * L ^ 2)
    let pre := ∫ s in Iio (-2/5 : ℝ), gaussian s
    let bulk := Real.exp (-18) * ((∫ s : ℝ, gaussian s) - (1 - E) / 2 * pre)
    let shell := -(18/5) * ((1 - E) * radialMass - E/2 * L ^ 2 * angularMass)
      - (1/40) * (1 - E) * Real.exp (-50)
    let K := 1 - E - 20000 * (E * L ^ 2)
    (bulk + shell ≤ Real.exp (-18) * Real.sqrt (Real.pi / 200)
      - (18/5) * K * radialMass - (1/40) * (1 - E) * Real.exp (-50)) ∧
    (32 ≤ 199 * L ^ 2 → bulk + shell ≤ -(2445896377 : ℝ) / 34359738368000) := by
  intro E pre bulk shell K
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := by
    change Real.exp (-200 * L ^ 2) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg L])
  have hpos := sub_nonneg.mpr hE1
  have hpre : 0 ≤ pre := integral_nonneg (fun s => (Real.exp_pos _).le)
  have hbulk : bulk ≤ Real.exp (-18) * Real.sqrt (Real.pi / 200) := by
    dsimp only [bulk]
    rw [show (∫ s : ℝ, gaussian s) = Real.sqrt (Real.pi / 200) from integral_gaussian 200]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (div_nonneg hpos (by norm_num)) hpre)) (Real.exp_pos _).le
  have hshell : shell ≤ -(18/5) * K * radialMass - (1/40) * (1 - E) * Real.exp (-50) := by
    have hang := mul_le_mul_of_nonneg_left angularMass_bound
      (show 0 ≤ E / 2 * L^2 by positivity)
    dsimp only [shell, K]
    nlinarith only [hang]
  have htotal := add_le_add hbulk hshell
  refine ⟨by linarith only [htotal], ?_⟩
  intro hL
  have hE : E ≤ 1 / (2 : ℝ)^32 := by
    change Real.exp (-200 * L ^ 2) ≤ _
    exact (Real.exp_le_exp.mpr (by nlinarith only [hL, sq_nonneg L] :
      -200 * L^2 ≤ - (32 : ℝ))).trans (by simpa using exp_neg_nat_le 32)
  have hEL : E * L ^ 2 ≤ 1 / (2 : ℝ)^32 := by
    have hle : L ^ 2 ≤ Real.exp (L ^ 2) := by
      linarith only [Real.add_one_le_exp (L ^ 2)]
    calc
      _ ≤ E * Real.exp (L ^ 2) := mul_le_mul_of_nonneg_left hle hE0
      _ = Real.exp (-199 * L ^ 2) := by
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (- (32 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hL])
      _ ≤ _ := by simpa using exp_neg_nat_le 32
  have hK : 1 - 20001 / (2 : ℝ)^32 ≤ K := by
    dsimp only [K]
    linarith only [hE, hEL]
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hmass := mul_le_mul hK radialMass_bound (by norm_num) hK0
  have hsqrt : Real.sqrt (Real.pi / 200) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by linarith only [Real.pi_lt_four])
  have hcolumn : Real.exp (-18) * Real.sqrt (Real.pi / 200) ≤ 1 / (2 : ℝ)^18 := by
    calc
      _ ≤ Real.exp (-18) * 1 := mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le
      _ ≤ _ := by simpa using exp_neg_nat_le 18
  have hpressure : 0 ≤ (1/40 : ℝ) * (1 - E) * Real.exp (-50) := by positivity
  have hconst :
      (1 : ℝ)/2^18 - (18/5) * ((1 - 20001 / (2 : ℝ)^32) * (1/48000)) =
        -(2445896377 : ℝ) / 34359738368000 := by norm_num
  linarith only [htotal, hcolumn, hmass, hpressure, hconst]

end MeasurementShellAveraging
