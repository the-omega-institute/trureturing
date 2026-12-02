/- GID: D5/S3/Weil/ZeroData/CenteredLi/Density
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Density
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Cayley substitution preserves exact Fourier integrals and weighted square energies. -/

import D5.S3.Weil.ZeroData.CenteredLi.Angle
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

def angleHeight (x : ℝ) : ℝ := (2 * Real.tan (x / 2))⁻¹

theorem measurable_angleHeight : Measurable angleHeight := by
  unfold angleHeight
  simp only [Real.tan_eq_sin_div_cos]
  fun_prop

theorem angleHeight_pos {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) : 0 < angleHeight x := by
  have ht : 0 < Real.tan (x / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])
  unfold angleHeight
  positivity

theorem angleHeight_theta {t : ℝ} (ht : 0 < t) : angleHeight (theta t) = t := by
  rw [angleHeight, theta_eq_arctan_inv ht]
  simp only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num), Real.tan_arctan]
  field_simp [ht.ne']

theorem theta_angleHeight {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    theta (angleHeight x) = x := by
  rw [theta_eq_arctan_inv (angleHeight_pos hx)]
  have ht : Real.tan (x / 2) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hrecip : (2 * angleHeight x)⁻¹ = Real.tan (x / 2) := by
    unfold angleHeight
    field_simp [ht]
  rw [hrecip, Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])]
  ring

theorem theta_image_Ioi {U : ℝ} (hU : 0 < U) :
    theta '' Ioi U = Ioo 0 (theta U) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨theta_pos t, theta_strictAnti ht⟩
  · intro hx
    have hxpi : x ∈ Ioo 0 Real.pi := ⟨hx.1, hx.2.trans (theta_lt_pi hU)⟩
    refine ⟨angleHeight x, ?_, theta_angleHeight hxpi⟩
    by_contra h
    have ht := theta_strictAnti.antitone (le_of_not_gt h)
    rw [theta_angleHeight hxpi] at ht
    exact (not_le_of_gt hx.2) ht

/-- Positive-angle density for a strict height tail; its Jacobian is `cayleyDenom`. -/
def tailAngleDensity (W : ℝ → ℂ) (U : ℝ) (x : ℝ) : ℂ :=
  (Ioo 0 (theta U)).indicator (fun x => cayleyDenom (angleHeight x) • W (angleHeight x)) x

theorem measurable_tailAngleDensity {W : ℝ → ℂ} (hW : Measurable W) (U : ℝ) :
    Measurable (tailAngleDensity W U) := by
  have hden : Measurable cayleyDenom := by unfold cayleyDenom; fun_prop
  apply Measurable.indicator _ measurableSet_Ioo
  exact (hden.comp measurable_angleHeight).smul
    (hW.comp measurable_angleHeight)

theorem tailAngleDensity_theta {W : ℝ → ℂ} {U t : ℝ}
    (hU : 0 < U) (ht : U < t) :
    tailAngleDensity W U (theta t) = cayleyDenom t • W t := by
  have ht0 : 0 < t := hU.trans ht
  have htheta : theta t ∈ Ioo 0 (theta U) := ⟨theta_pos t, theta_strictAnti ht⟩
  rw [tailAngleDensity, Set.indicator_of_mem htheta,
    angleHeight_theta ht0]

private theorem theta_abs_deriv (t : ℝ) :
    |-1 / cayleyDenom t| = (cayleyDenom t)⁻¹ := by
  rw [abs_div, abs_neg, abs_one, abs_of_pos (cayleyDenom_pos t), one_div]

/-- Exact Fourier substitution from a strict height tail to a positive angle interval. -/
theorem integral_tailAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) (n : ℕ) :
    (∫ x in Ioo 0 (theta U),
      tailAngleDensity W U x * Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ)))) =
      ∫ t in Ioi U, W t * q t ^ n := by
  rw [← theta_image_Ioi hU]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tailAngleDensity_theta hU ht, theta_abs_deriv, ← q_pow_eq_exp_theta,
    smul_mul_assoc, smul_smul, inv_mul_cancel₀ (cayleyDenom_pos t).ne', one_smul]

/-- The exact square-density Jacobian has one surviving factor `cayleyDenom`. -/
theorem integral_sq_tailAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) :
    (∫ x in Ioo 0 (theta U), ‖tailAngleDensity W U x‖ ^ 2) =
      ∫ t in Ioi U, cayleyDenom t * ‖W t‖ ^ 2 := by
  rw [← theta_image_Ioi hU]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tailAngleDensity_theta hU ht, theta_abs_deriv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (cayleyDenom_pos t), smul_eq_mul, mul_pow]
  field_simp [(cayleyDenom_pos t).ne'] <;> ring

theorem integrable_sq_tailAngleDensity_iff {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) :
    IntegrableOn (fun x => ‖tailAngleDensity W U x‖ ^ 2) (Ioo 0 (theta U)) ↔
      IntegrableOn (fun t => cayleyDenom t * ‖W t‖ ^ 2) (Ioi U) := by
  rw [← theta_image_Ioi hU]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn]
  apply integrableOn_congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tailAngleDensity_theta hU ht, theta_abs_deriv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (cayleyDenom_pos t), smul_eq_mul, mul_pow]
  field_simp [(cayleyDenom_pos t).ne'] <;> ring

theorem theta_image_Ioo {U : ℝ} (hU : 0 < U) :
    theta '' Ioo 0 U = Ioo (theta U) Real.pi := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨theta_strictAnti ht.2, theta_lt_pi ht.1⟩
  · intro hx
    have hxpi : x ∈ Ioo 0 Real.pi := ⟨(theta_pos U).trans hx.1, hx.2⟩
    refine ⟨angleHeight x, ⟨angleHeight_pos hxpi, ?_⟩, theta_angleHeight hxpi⟩
    by_contra h
    have ht := theta_strictAnti.antitone (le_of_not_gt h)
    rw [theta_angleHeight hxpi] at ht
    exact (not_le_of_gt hx.1) ht

/-- Exact finite smooth-head substitution; open endpoints do not change its integral. -/
theorem integral_angle_head (W : ℝ → ℂ) {U : ℝ} (hU : 0 < U) (n : ℕ) :
    (∫ x in Ioo (theta U) Real.pi,
      (cayleyDenom (angleHeight x) • W (angleHeight x)) *
        Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ)))) =
      ∫ t in Ioo 0 U, W t * q t ^ n := by
  rw [← theta_image_Ioo hU]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [angleHeight_theta ht.1, theta_abs_deriv, ← q_pow_eq_exp_theta,
    smul_mul_assoc, smul_smul, inv_mul_cancel₀ (cayleyDenom_pos t).ne', one_smul]

private theorem integral_on_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : MeasurableSet s) (hsub : s ⊆ Ioc a b)
    (hzero : ∀ x ∉ s, f x = 0) :
    (∫ x in a..b, f x) = ∫ x in s, f x := by
  have heq : s.indicator f = f := by
    funext x
    by_cases hx : x ∈ s
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  rw [intervalIntegral.integral_of_le hab]
  calc
    (∫ x in Ioc a b, f x) = ∫ x in Ioc a b, s.indicator f x := by simp only [heq]
    _ = ∫ x in Ioc a b ∩ s, f x := setIntegral_indicator hs
    _ = ∫ x in s, f x := by rw [Set.inter_eq_right.mpr hsub]

theorem tailAngleDensity_eq_zero {W : ℝ → ℂ} {U x : ℝ}
    (hx : x ∉ Ioo 0 (theta U)) : tailAngleDensity W U x = 0 :=
  Set.indicator_of_notMem hx _

private theorem tail_support_subset {U : ℝ} (hU : 0 < U) :
    Ioo 0 (theta U) ⊆ Ioc (-Real.pi) Real.pi := by
  intro x hx
  exact ⟨by linarith [hx.1, Real.pi_pos], (hx.2.trans (theta_lt_pi hU)).le⟩

theorem intervalIntegral_tailAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) (n : ℕ) :
    (∫ x in -Real.pi..Real.pi,
      tailAngleDensity W U x * Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ)))) =
      ∫ t in Ioi U, W t * q t ^ n := by
  rw [integral_on_support (by linarith [Real.pi_pos]) measurableSet_Ioo
    (tail_support_subset hU) (by
      intro x hx
      rw [tailAngleDensity_eq_zero hx, zero_mul])]
  exact integral_tailAngleDensity hU n

theorem intervalIntegral_sq_tailAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) :
    (∫ x in -Real.pi..Real.pi, ‖tailAngleDensity W U x‖ ^ 2) =
      ∫ t in Ioi U, cayleyDenom t * ‖W t‖ ^ 2 := by
  rw [integral_on_support (by linarith [Real.pi_pos]) measurableSet_Ioo
    (tail_support_subset hU) (by
      intro x hx
      rw [tailAngleDensity_eq_zero hx, norm_zero, zero_pow (by norm_num : 2 ≠ 0)])]
  exact integral_sq_tailAngleDensity hU

theorem memLp_tailAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U)
    (hW : Measurable W)
    (hW2 : IntegrableOn (fun t => cayleyDenom t * ‖W t‖ ^ 2) (Ioi U)) :
    MemLp (tailAngleDensity W U) 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hsq := (integrable_sq_tailAngleDensity_iff hU).mpr hW2
  have hsquare : (Ioo 0 (theta U)).indicator
      (fun x => ‖tailAngleDensity W U x‖ ^ 2) =
      (fun x => ‖tailAngleDensity W U x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Ioo 0 (theta U)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, tailAngleDensity_eq_zero hx, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
  have hglobal : Integrable (fun x => ‖tailAngleDensity W U x‖ ^ 2) := by
    rw [← hsquare]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hsq
  exact ((memLp_two_iff_integrable_sq_norm
    (measurable_tailAngleDensity hW U).aestronglyMeasurable).mpr hglobal).restrict _

def headAngleDensity (W : ℝ → ℂ) (U : ℝ) (x : ℝ) : ℂ :=
  (Ioo (theta U) Real.pi).indicator
    (fun x => cayleyDenom (angleHeight x) • W (angleHeight x)) x

theorem measurable_headAngleDensity {W : ℝ → ℂ} (hW : Measurable W) (U : ℝ) :
    Measurable (headAngleDensity W U) := by
  have hden : Measurable cayleyDenom := by unfold cayleyDenom; fun_prop
  apply Measurable.indicator _ measurableSet_Ioo
  exact (hden.comp measurable_angleHeight).smul
    (hW.comp measurable_angleHeight)

theorem headAngleDensity_theta {W : ℝ → ℂ} {U t : ℝ}
    (ht : t ∈ Ioo 0 U) :
    headAngleDensity W U (theta t) = cayleyDenom t • W t := by
  have htheta : theta t ∈ Ioo (theta U) Real.pi :=
    ⟨theta_strictAnti ht.2, theta_lt_pi ht.1⟩
  rw [headAngleDensity, Set.indicator_of_mem htheta, angleHeight_theta ht.1]

private theorem head_support_subset {U : ℝ} :
    Ioo (theta U) Real.pi ⊆ Ioc (-Real.pi) Real.pi := by
  intro x hx
  exact ⟨by linarith [hx.1, theta_pos U, Real.pi_pos], hx.2.le⟩

theorem intervalIntegral_headAngleDensity (W : ℝ → ℂ) {U : ℝ} (hU : 0 < U) (n : ℕ) :
    (∫ x in -Real.pi..Real.pi,
      headAngleDensity W U x * Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ)))) =
      ∫ t in Ioo 0 U, W t * q t ^ n := by
  rw [integral_on_support (by linarith [Real.pi_pos]) measurableSet_Ioo
    head_support_subset (by
      intro x hx
      rw [headAngleDensity, Set.indicator_of_notMem hx, zero_mul])]
  calc
    _ = ∫ x in Ioo (theta U) Real.pi,
        (cayleyDenom (angleHeight x) • W (angleHeight x)) *
          Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [headAngleDensity, Set.indicator_of_mem hx]
    _ = _ := integral_angle_head W hU n

theorem intervalIntegral_sq_headAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U) :
    (∫ x in -Real.pi..Real.pi, ‖headAngleDensity W U x‖ ^ 2) =
      ∫ t in Ioo 0 U, cayleyDenom t * ‖W t‖ ^ 2 := by
  rw [integral_on_support (by linarith [Real.pi_pos]) measurableSet_Ioo
    head_support_subset (by
      intro x hx
      rw [headAngleDensity, Set.indicator_of_notMem hx, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]), ← theta_image_Ioo hU]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [headAngleDensity_theta ht, theta_abs_deriv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (cayleyDenom_pos t), smul_eq_mul, mul_pow]
  field_simp [(cayleyDenom_pos t).ne'] <;> ring

theorem memLp_headAngleDensity {W : ℝ → ℂ} {U : ℝ} (hU : 0 < U)
    (hW : Measurable W)
    (hW2 : IntegrableOn (fun t => cayleyDenom t * ‖W t‖ ^ 2) (Ioo 0 U)) :
    MemLp (headAngleDensity W U) 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hsq : IntegrableOn (fun x => ‖headAngleDensity W U x‖ ^ 2)
      (Ioo (theta U) Real.pi) := by
    rw [← theta_image_Ioo hU,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t _ => (hasDerivAt_theta t).hasDerivWithinAt)
        theta_strictAnti.injective.injOn]
    apply hW2.congr_fun _ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [headAngleDensity_theta ht, theta_abs_deriv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (cayleyDenom_pos t), smul_eq_mul, mul_pow]
    field_simp [(cayleyDenom_pos t).ne'] <;> ring
  have hsquare : (Ioo (theta U) Real.pi).indicator
      (fun x => ‖headAngleDensity W U x‖ ^ 2) =
      (fun x => ‖headAngleDensity W U x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Ioo (theta U) Real.pi
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, headAngleDensity, Set.indicator_of_notMem hx,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hglobal : Integrable (fun x => ‖headAngleDensity W U x‖ ^ 2) := by
    rw [← hsquare]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hsq
  exact ((memLp_two_iff_integrable_sq_norm
    (measurable_headAngleDensity hW U).aestronglyMeasurable).mpr hglobal).restrict _

end D5.S3.Weil.ZeroData.CenteredLi
