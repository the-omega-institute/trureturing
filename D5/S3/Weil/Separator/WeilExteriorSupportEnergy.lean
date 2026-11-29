/- GID: D5/S3/Weil/Separator/WeilExteriorSupportEnergy
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/WeilExteriorSupportEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound native Archimedean jump energy by a support-volume radial tail. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Weil.Separator.WeilSmallSupportCoercive
import Mathlib.MeasureTheory.Group.LIntegral
import D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy

/-! A support-volume bound for the native positive-shift gamma energy. -/

noncomputable section

namespace D5.S3.Weil.Separator.WeilExteriorSupportEnergy

open MeasureTheory Set
open D5.S3.Weil.TestFunctions
open D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open scoped NNReal ENNReal ComplexConjugate

open private integrable_normSq integrable_correlation
  translation_energy_nonnegative from
  D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open private integrable_jump from
  D5.S3.Weil.Separator.WeilSmallSupportCoercive

private theorem integrable_translation_normSq (f : WeilTestFunction) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.normSq (f x - f (x - t))) := by
  have hMass := integrable_normSq f
  have hShift := hMass.comp_sub_right t
  have hCorr := (integrable_correlation f t).re.const_mul 2
  simpa only [Complex.normSq_sub, Pi.add_def, Pi.sub_def,
    RCLike.re_eq_complex_re] using (hMass.add hShift).sub hCorr

private theorem translation_energy_even (f : WeilTestFunction) (t : ℝ) :
    translationEnergy f (-t) = translationEnergy f t := by
  unfold translationEnergy
  simp only [sub_neg_eq_add]
  calc
    (∫ x : ℝ, Complex.normSq (f x - f (x + t))) =
        ∫ x : ℝ, Complex.normSq (f (x + t) - f x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Complex.normSq_eq_norm_sq]
      exact congrArg (fun a : ℝ => a ^ 2) (norm_sub_rev (f x) (f (x + t)))
    _ = ∫ x : ℝ, Complex.normSq (f (x + t) - f ((x + t) - t)) := by simp
    _ = ∫ x : ℝ, Complex.normSq (f x - f (x - t)) :=
      integral_add_right_eq_self (fun x : ℝ => Complex.normSq (f x - f (x - t))) t

private theorem translation_energy_lintegral (f : WeilTestFunction) (t : ℝ) :
    ENNReal.ofReal (translationEnergy f t) =
      ∫⁻ x : ℝ, ENNReal.ofReal (Complex.normSq (f x - f (x - t))) := by
  exact ofReal_integral_eq_lintegral_ofReal (integrable_translation_normSq f t)
    (Filter.Eventually.of_forall fun x => Complex.normSq_nonneg _)

/-- The full radial Dirichlet energy is twice the native positive-shift jump energy. -/
private theorem radial_energy_eq_twice_jump (f : WeilTestFunction) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal (archimedeanJumpDensity |x - y|) *
        ENNReal.ofReal (Complex.normSq (f x - f y))) =
      2 * ENNReal.ofReal (archimedeanJumpEnergy f) := by
  let Q : ℝ → ℝ → ℝ≥0∞ := fun x t =>
    ENNReal.ofReal (archimedeanJumpDensity |t|) *
      ENNReal.ofReal (Complex.normSq (f x - f (x - t)))
  let H : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (archimedeanJumpDensity |t|) *
      ENNReal.ofReal (translationEnergy f t)
  have hf : Continuous (f : ℝ → ℂ) := f.continuous
  have hQ : Measurable (Function.uncurry Q) := by
    have hK : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (archimedeanJumpDensity |p.2|)) := by
      unfold archimedeanJumpDensity
      fun_prop
    have hN : Continuous (fun p : ℝ × ℝ =>
        Complex.normSq (f p.1 - f (p.1 - p.2))) := by
      fun_prop
    exact hK.mul hN.measurable.ennreal_ofReal
  have hFull :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal (archimedeanJumpDensity |x - y|) *
          ENNReal.ofReal (Complex.normSq (f x - f y))) = ∫⁻ t : ℝ, H t := by
    calc
      _ = ∫⁻ x : ℝ, ∫⁻ t : ℝ, Q x t := by
        apply lintegral_congr
        intro x
        let G : ℝ → ℝ≥0∞ := fun y =>
          ENNReal.ofReal (archimedeanJumpDensity |x - y|) *
            ENNReal.ofReal (Complex.normSq (f x - f y))
        change (∫⁻ y : ℝ, G y) = ∫⁻ t : ℝ, Q x t
        calc
          _ = ∫⁻ t : ℝ, G (x - t) := (lintegral_sub_left_eq_self G x).symm
          _ = _ := by
            apply lintegral_congr
            intro t
            have hxt : x - (x - t) = t := by ring
            simp only [G, Q, hxt]
      _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, Q x t := lintegral_lintegral_swap hQ.aemeasurable
      _ = ∫⁻ t : ℝ, H t := by
        apply lintegral_congr
        intro t
        dsimp only [Q, H]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← translation_energy_lintegral f t]
  have hEven (t : ℝ) : H (-t) = H t := by
    dsimp only [H]
    rw [abs_neg, translation_energy_even]
  have hNeg : (∫⁻ t : ℝ in Iio 0, H t) = ∫⁻ t : ℝ in Ioi 0, H t := by
    rw [← lintegral_indicator measurableSet_Iio,
      ← lintegral_indicator measurableSet_Ioi]
    calc
      _ = ∫⁻ t : ℝ, (Ioi (0 : ℝ)).indicator H (-t) := by
        apply lintegral_congr
        intro t
        by_cases ht : t < 0
        · have hnt : 0 < -t := by linarith
          rw [indicator_of_mem (s := Iio (0 : ℝ)) (a := t) ht,
            indicator_of_mem (s := Ioi (0 : ℝ)) (a := -t) hnt, hEven]
        · have hnt : ¬ 0 < -t := by linarith
          rw [indicator_of_notMem (s := Iio (0 : ℝ)) (a := t) ht,
            indicator_of_notMem (s := Ioi (0 : ℝ)) (a := -t) hnt]
      _ = _ := lintegral_neg_eq_self ((Ioi (0 : ℝ)).indicator H)
  have hHalf : (∫⁻ t : ℝ in Ioi 0, H t) =
      ENNReal.ofReal (archimedeanJumpEnergy f) := by
    have hNN : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t : ℝ => archimedeanJumpDensity t * translationEnergy f t) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact mul_nonneg (jump_density_nonnegative ht) (translation_energy_nonnegative f t)
    rw [archimedeanJumpEnergy,
      ofReal_integral_eq_lintegral_ofReal (integrable_jump f) hNN]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [H]
    rw [abs_of_pos ht, ENNReal.ofReal_mul (jump_density_nonnegative ht)]
  rw [hFull]
  calc
    _ = (∫⁻ t : ℝ in Ioi 0, H t) + ∫⁻ t : ℝ in Iic 0, H t := by
      simpa only [compl_Ioi] using (lintegral_add_compl H measurableSet_Ioi).symm
    _ = (∫⁻ t : ℝ in Ioi 0, H t) + ∫⁻ t : ℝ in Iio 0, H t := by
      rw [setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
    _ = 2 * ENNReal.ofReal (archimedeanJumpEnergy f) := by
      rw [hNeg, hHalf, two_mul]

private def extendedJumpKernel (r : ℝ≥0) : ℝ≥0∞ :=
  if r = 0 then ∞ else ENNReal.ofReal (archimedeanJumpDensity r)

private theorem extendedJumpKernel_antitone : Antitone extendedJumpKernel := by
  intro a b hab
  by_cases ha : a = 0
  · simp [extendedJumpKernel, ha]
  have haR : 0 < (a : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr ha : 0 < a)
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbR : 0 < (b : ℝ) := haR.trans_le habR
  have hb : b ≠ 0 := by
    intro hb
    simp only [hb, NNReal.coe_zero] at hbR
    exact (lt_irrefl (0 : ℝ)) hbR
  simp only [extendedJumpKernel, ite_eq_right ha, ite_eq_right hb]
  apply ENNReal.ofReal_le_ofReal
  have hNum : Real.exp (-(b : ℝ) / 2) ≤ Real.exp (-(a : ℝ) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hDenA : 0 < 1 - Real.exp (-2 * (a : ℝ)) := by
    have hExp : Real.exp (-2 * (a : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hDenB : 0 < 1 - Real.exp (-2 * (b : ℝ)) := by
    have hExp : Real.exp (-2 * (b : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hDen : 1 - Real.exp (-2 * (a : ℝ)) ≤ 1 - Real.exp (-2 * (b : ℝ)) := by
    have hExp : Real.exp (-2 * (b : ℝ)) ≤ Real.exp (-2 * (a : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  unfold archimedeanJumpDensity
  calc
    _ ≤ Real.exp (-(a : ℝ) / 2) / (1 - Real.exp (-2 * (b : ℝ))) :=
      div_le_div_of_nonneg_right hNum hDenB.le
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hDenA hDen

private theorem extended_radial_energy_eq (f : WeilTestFunction) :
    D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.energy extendedJumpKernel (f : ℝ → ℂ) =
      2 * ENNReal.ofReal (archimedeanJumpEnergy f) := by
  unfold D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.energy
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal (archimedeanJumpDensity |x - y|) *
          ENNReal.ofReal (Complex.normSq (f x - f y)) := by
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      by_cases hxy : x = y
      · subst y
        simp [D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.radial, extendedJumpKernel]
      · have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hn : ‖y - x‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hyx
        unfold D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.radial
        rw [extendedJumpKernel, ite_eq_right hn]
        have hNorm : (‖y - x‖₊ : ℝ) = |x - y| := by
          change ‖y - x‖ = |x - y|
          rw [Real.norm_eq_abs, abs_sub_comm]
        rw [hNorm]
    _ = _ := radial_energy_eq_twice_jump f

private theorem extended_tail_eq_native (r : ℝ≥0) (hr : 0 < r) :
    D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.tail extendedJumpKernel r =
      ∫⁻ y : ℝ in (Ioo (-(r : ℝ)) r)ᶜ,
        ENNReal.ofReal (archimedeanJumpDensity |y|) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.tail
  apply setLIntegral_congr_fun measurableSet_Ioo.compl
  intro y hy
  have hy0 : y ≠ 0 := by
    intro hy0
    subst y
    exact hy (show (0 : ℝ) ∈ Ioo (-(r : ℝ)) r from ⟨by linarith, hrR⟩)
  have hn : ‖y‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hy0
  change extendedJumpKernel ‖y‖₊ = _
  simp only [extendedJumpKernel, ite_eq_right hn]
  change ENNReal.ofReal (archimedeanJumpDensity ‖y‖) = _
  rw [Real.norm_eq_abs]

/-- A bound on the length of the actual support forces a native gamma-jump
energy floor. The tail is the full radial tail outside the centered interval. -/
theorem support_volume_jump_energy_lower (f : WeilTestFunction)
    (S : Set ℝ) (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, f x = 0)
    (r : ℝ≥0) (hr : 0 < r)
    (hvol : volume S ≤ ENNReal.ofReal (2 * (r : ℝ))) :
    (∫⁻ y : ℝ in (Ioo (-(r : ℝ)) r)ᶜ,
        ENNReal.ofReal (archimedeanJumpDensity |y|)) * ENNReal.ofReal (l2Mass f) ≤
      ENNReal.ofReal (archimedeanJumpEnergy f) := by
  have hMass : D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.mass (f : ℝ → ℂ) =
      ENNReal.ofReal (l2Mass f) := by
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_normSq f)
      (Filter.Eventually.of_forall fun x => Complex.normSq_nonneg _)).symm
  have h := D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy.radial_energy_lower
    extendedJumpKernel extendedJumpKernel_antitone (f : ℝ → ℂ) f.continuous.measurable
      S hS hsupp r hvol
  rw [extended_tail_eq_native r hr, hMass, extended_radial_energy_eq f] at h
  have hHalf := mul_le_mul_of_nonneg_left h (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [ENNReal.inv_mul_cancel_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] using hHalf

#print axioms support_volume_jump_energy_lower

end D5.S3.Weil.Separator.WeilExteriorSupportEnergy
