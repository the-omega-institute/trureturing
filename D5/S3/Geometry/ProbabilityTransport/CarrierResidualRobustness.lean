/- GID: D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: An essential-supremum test for persistence of a residual minimum under signed density errors. -/

import D5.S3.Geometry.ProbabilityTransport.ResidualBandStability
import Mathlib.MeasureTheory.Function.EssSup

/-! # Exact robustness on a fixed carrier

For each competing threshold, the essential supremum of the hinge difference
gives the largest possible decrease of its residual gap per unit of error.
Signed densities concentrated on positive-measure level sets approach that bound.
-/

namespace CostTransport.CarrierResidualRobustness

open MeasureTheory Set
open CostTransport.ResidualBandStability (realize_upper_tilt)
open scoped ENNReal

private theorem concentrate (Q : Measure ℝ) [IsFiniteMeasure Q] {A : Set ℝ}
    (hA : MeasurableSet A) (hMass : 0 < Q A) {c ρ : ℝ} (hc : 0 < c)
    (hQ : ∀ᵐ w ∂Q, c ≤ w) (hρ : 0 ≤ ρ) :
    ∃ e : ℝ → ℝ, Integrable e Q ∧ (∀ w, 0 ≤ e w) ∧
      (∀ w ∉ A, e w = 0) ∧ (∫ w, |e w / w| ∂Q) = ρ := by
  let ν := Q.restrict A
  have hν : ∀ᵐ w ∂ν, c ≤ w := ae_mono (Measure.restrict_le_self (s := A)) hQ
  have hνMass : 0 < ν (Ici c) := by
    have hI : ν (Ici c) = ν univ := measure_congr
      (hν.mono fun w hw => by simp [Set.mem_Ici, hw])
    rw [hI, show ν univ = Q A by exact Measure.restrict_apply_univ A]
    exact hMass
  obtain ⟨f, hf, _, _, hBudget⟩ := realize_upper_tilt ν hc le_rfl hν hνMass ρ
  let e : ℝ → ℝ := A.indicator (fun w => |f w|)
  refine ⟨e, (integrable_indicator_iff hA).2 hf.abs, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ A <;> simp [e, hw]
  · intro w hw
    simp [e, hw]
  · have hEq (w : ℝ) : |e w / w| = A.indicator (fun w => |f w / w|) w := by
      by_cases hw : w ∈ A <;> simp [e, hw, abs_div]
    simp_rw [hEq]
    rw [integral_indicator hA]
    exact hBudget.trans (abs_of_nonneg hρ)

open CostTransport.SignedResidualTailCheck (reciprocal_integrable)

private theorem sharp_weight (Q : Measure ℝ) [IsFiniteMeasure Q] (F : ℝ → ℝ)
    (hm : Measurable F) {B c ρ D : ℝ} (hF : ∀ w, 0 ≤ F w ∧ F w ≤ B)
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hρ : 0 ≤ ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∀ w, 0 ≤ e w) →
      (∫ w, |e w / w| ∂Q) ≤ ρ → (∫ w, |e w / w| * F w ∂Q) ≤ D) ↔
      ρ * (essSup (fun w => ENNReal.ofReal (F w)) Q).toReal ≤ D := by
  let M := essSup (fun w => ENNReal.ofReal (F w)) Q
  have hM : M ≤ ENNReal.ofReal B :=
    essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal (hF w).2)
  have hFinite : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hMbound : ∀ᵐ w ∂Q, F w ≤ M.toReal := by
    filter_upwards [ENNReal.ae_le_essSup (μ := Q) (fun w => ENNReal.ofReal (F w))] with w h
    simpa only [ENNReal.toReal_ofReal (hF w).1] using ENNReal.toReal_mono hFinite h
  have integrableProduct (e : ℝ → ℝ) (he : Integrable e Q) :
      Integrable (fun w => |e w / w| * F w) Q := by
    refine (reciprocal_integrable Q e he hc hQ).abs.mul_bdd (c := B)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    simpa only [Real.norm_of_nonneg (hF w).1] using (hF w).2
  constructor
  · intro h
    have hD : 0 ≤ D := by simpa using h (fun _ => 0) (integrable_const 0) (by simp) (by simpa using hρ)
    change ρ * M.toReal ≤ D
    by_contra! hbad
    have hρpos : 0 < ρ := by
      by_contra! h
      have hzero := le_antisymm h hρ
      simp [hzero, not_lt.mpr hD] at hbad
    obtain ⟨s, hsLo, hsHi⟩ := exists_between ((div_lt_iff₀ hρpos).2 (by linarith : D < M.toReal * ρ))
    let A := {w | s < F w}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hm
    have hMass : 0 < Q A := by
      by_contra! h
      have hZero : Q A = 0 := le_antisymm h bot_le
      have hAE : ∀ᵐ w ∂Q, F w ≤ s := (ae_iff.mpr (by simpa only [not_le] using hZero))
      have hS : 0 ≤ s := by linarith [div_nonneg hD hρ]
      have hLe : M ≤ ENNReal.ofReal s :=
        essSup_le_of_ae_le _ (hAE.mono fun _ hw => ENNReal.ofReal_le_ofReal hw)
      have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
      exact (not_le_of_gt hsHi) (by simpa only [ENNReal.toReal_ofReal hS] using hReal)
    obtain ⟨e, he, hePos, heZero, hBudget⟩ := concentrate Q hA hMass hc hQ hρ
    have hLower :
        (∫ w, |e w / w| * s ∂Q) ≤ ∫ w, |e w / w| * F w ∂Q := by
      refine integral_mono_ae ((reciprocal_integrable Q e he hc hQ).abs.mul_const s)
        (integrableProduct e he) (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ A
      · exact mul_le_mul_of_nonneg_left (show s ≤ F w from le_of_lt hw) (abs_nonneg _)
      · simp [heZero w hw]
    rw [integral_mul_const, hBudget] at hLower
    exact (not_le_of_gt ((div_lt_iff₀ hρpos).mp hsLo)) (by
      linarith [hLower.trans (h e he hePos hBudget.le)])
  · intro h e he _ hBudget
    calc
      _ ≤ ∫ w, |e w / w| * M.toReal ∂Q := by
        refine integral_mono_ae (integrableProduct e he)
          ((reciprocal_integrable Q e he hc hQ).abs.mul_const _) ?_
        exact hMbound.mono fun w hw => mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ = (∫ w, |e w / w| ∂Q) * M.toReal := integral_mul_const _ _
      _ ≤ ρ * M.toReal := mul_le_mul_of_nonneg_right hBudget ENNReal.toReal_nonneg
      _ ≤ D := h

open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)

private theorem normalized_kernel (t : ℝ) {w : ℝ} (hw : 0 < w) :
    max (1 - t / w) 0 = max (w - t) 0 / w := by
  apply (eq_div_iff hw.ne').2
  rw [max_mul_of_nonneg _ _ hw.le, zero_mul]
  congr 1
  field_simp

private theorem correction_sub (Q : Measure ℝ) (e : ℝ → ℝ) (he : Integrable e Q)
    (hQ : ∀ᵐ w ∂Q, 0 < w) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    correction Q e q - correction Q e t =
      ∫ w, (e w / w) * (max (w - q) 0 - max (w - t) 0) ∂Q := by
  unfold correction
  rw [← integral_sub (weighted_kernel_integrable Q e he hQ hq)
    (weighted_kernel_integrable Q e he hQ ht)]
  apply integral_congr_ae
  filter_upwards [hQ] with w hw
  simp only [normalized_kernel q hw, normalized_kernel t hw]
  ring

private theorem correction_add (Q : Measure ℝ) (g e : ℝ → ℝ)
    (hg : Integrable g Q) (he : Integrable e Q)
    (hQ : ∀ᵐ w ∂Q, 0 < w) {t : ℝ} (ht : 0 ≤ t) :
    correction Q (g + e) t = correction Q g t + correction Q e t := by
  unfold correction
  simp only [Pi.add_apply, add_mul]
  exact integral_add (weighted_kernel_integrable Q g hg hQ ht)
    (weighted_kernel_integrable Q e he hQ ht)

/-- The minimum survives every signed density error of the prescribed reciprocal norm
exactly when every residual gap covers the sharp error on its carrier. -/
theorem stable_iff_essential_gap (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l q r ρ : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hq : q ∈ Icc l r) (hρ : 0 ≤ ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
      IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
    ∀ t ∈ Icc l r, ρ * (essSup (fun w =>
      ENNReal.ofReal |max (w - t) 0 - max (w - q) 0|) Q).toReal ≤
      correction Q g t - correction Q g q := by
  have hPos := hQ.mono fun _ hw => hc.trans_le hw
  have hqPos : 0 ≤ q := hc.le.trans (hcl.trans hq.1)
  let F (t w : ℝ) := |max (w - t) 0 - max (w - q) 0|
  have hF (t : ℝ) : ∀ w, 0 ≤ F t w ∧ F t w ≤ |t - q| := by
    intro w
    refine ⟨abs_nonneg _, ?_⟩
    have h := abs_max_sub_max_le_abs (w-t) (w-q) (0 : ℝ)
    rw [show w - t - (w - q) = -(t-q) by ring, abs_neg] at h
    exact h
  have hMeas (t : ℝ) : Measurable (F t) := by
    unfold F
    fun_prop
  constructor
  · intro h t ht
    have htPos : 0 ≤ t := hc.le.trans (hcl.trans ht.1)
    apply (sharp_weight Q (F t) (hMeas t) (hF t) hc hQ hρ).mp
    intro e he hePos hBudget
    let err : ℝ → ℝ := if q ≤ t then e else -e
    have hErr : Integrable err Q := by
      by_cases hqt : q ≤ t <;> simp [err, hqt, he, he.neg]
    have hErrBudget : (∫ w, |err w / w| ∂Q) ≤ ρ := by
      by_cases hqt : q ≤ t <;>
        simpa [err, hqt, Pi.neg_apply, neg_div] using hBudget
    have hmin : correction Q (g + err) q ≤ correction Q (g + err) t :=
      h err hErr hErrBudget ht
    rw [correction_add Q g err hg hErr hPos hqPos,
      correction_add Q g err hg hErr hPos htPos] at hmin
    have hEq : correction Q err q - correction Q err t =
        ∫ w, |e w / w| * F t w ∂Q := by
      rw [correction_sub Q err hErr hPos hqPos htPos]
      apply integral_congr_ae
      filter_upwards [hPos] with w hw
      rw [abs_of_nonneg (div_nonneg (hePos w) hw.le)]
      by_cases hqt : q ≤ t
      · have hM := max_le_max_right 0 (sub_le_sub_left hqt w)
        simp [err, hqt, F, abs_of_nonpos (sub_nonpos.mpr hM)]
      · have hM := max_le_max_right 0 (sub_le_sub_left (le_of_not_ge hqt) w)
        rw [show err w = -e w by simp [err, hqt], neg_div]
        simp only [F, abs_of_nonneg (sub_nonneg.mpr hM)]
        ring
    linarith
  · intro h e he hBudget t ht
    have htPos : 0 ≤ t := hc.le.trans (hcl.trans ht.1)
    change correction Q (g + e) q ≤ correction Q (g + e) t
    rw [correction_add Q g e hg he hPos hqPos,
      correction_add Q g e hg he hPos htPos]
    have hΔ := (sharp_weight Q (F t) (hMeas t) (hF t) hc hQ hρ).mpr (h t ht)
      (fun w => |e w|) he.abs (fun _ => abs_nonneg _) (by simpa [abs_div] using hBudget)
    simp only [abs_div, abs_abs] at hΔ
    have hInt :
        Integrable (fun w => |e w / w| * F t w) Q := by
      refine (reciprocal_integrable Q e he hc hQ).abs.mul_bdd (c := |t-q|)
        (hMeas t).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
      simpa [Real.norm_of_nonneg (hF t w).1] using (hF t w).2
    have hIntSub :
        Integrable (fun w => (e w / w) * (max (w-q) 0 - max (w-t) 0)) Q := by
      refine (reciprocal_integrable Q e he hc hQ).mul_bdd (c := |t-q|) ?_ ?_
      · exact (((measurable_id.sub measurable_const).max measurable_const).sub
          ((measurable_id.sub measurable_const).max measurable_const)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun w => by
          simpa [Real.norm_eq_abs, F, abs_sub_comm] using (hF t w).2
    have hUpper := integral_mono hIntSub hInt (fun w => by
      simpa [abs_mul, F, abs_sub_comm] using
        (le_abs_self ((e w / w) * (max (w-q) 0 - max (w-t) 0))))
    rw [← correction_sub Q e he hPos hqPos htPos] at hUpper
    have hΔ' : (∫ w, |e w / w| * F t w ∂Q) ≤ correction Q g t - correction Q g q := by
      simpa only [abs_div] using hΔ
    linarith [hUpper.trans hΔ']

end CostTransport.CarrierResidualRobustness
