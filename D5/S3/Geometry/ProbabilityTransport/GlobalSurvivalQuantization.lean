/- GID: D5/S3/Geometry/ProbabilityTransport/GlobalSurvivalQuantization
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/GlobalSurvivalQuantization
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Uniform signed survival transport and stability of the infimal correction error. -/

import D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
import D5.S3.Analytic.Interpolation.RelativeBandRecovery
import Mathlib.Tactic.Linarith

/-! # Stability of global survival correction under a coupling -/

namespace CostTransport.GlobalSurvivalQuantization

open MeasureTheory Set Filter CostTransport.ReciprocalMomentCorrection
open scoped NNReal

/-- Survival at threshold `t` for a uniform transition time on the interval ending at `w`. -/
noncomputable def kernel (t w : ℝ) : ℝ := max (1 - t / w) 0

private theorem kernel_measurable (t : ℝ) : Measurable (kernel t) :=
  (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const

private theorem kernel_nonneg (t w : ℝ) : 0 ≤ kernel t w := le_max_right _ _

private theorem kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a t : ℝ} (ha : 0 < a) (hs : ∀ᵐ w ∂μ, a ≤ w) (ht : 0 ≤ t) :
    Integrable (kernel t) μ := by
  refine Integrable.of_bound (kernel_measurable t).aestronglyMeasurable 1 ?_
  filter_upwards [hs] with w hw
  have hn : 0 ≤ kernel t w := le_max_right _ _
  rw [Real.norm_of_nonneg hn]
  exact max_le (by linarith [div_nonneg ht (ha.trans_le hw).le]) zero_le_one

private theorem kernel_bound {t w v : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (hv : 0 < v) :
    |kernel t w - kernel t v| ≤ |w-v| / max w v := by
  have swing {l r : ℝ} (hl : 0 < l) (hle : l ≤ r) :
      |kernel t r - kernel t l| ≤ (r - l) / r := by
    obtain ⟨hn, hbound⟩ :=
      D5.S3.Analytic.Interpolation.RelativeBandRecovery.survivalKernel_swing hl le_rfl hle ht
    exact (abs_of_nonneg hn).trans_le hbound
  rcases le_total v w with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact swing hv h
  · rw [abs_sub_comm, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact swing hw h

/-- A single transported profile controls every nonnegative threshold by the bounded relative cost. -/
theorem exists_uniform_survival_transport (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (ℝ × ℝ)) (hπ : IsCoupling π μ ν) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ᵐ w ∂μ, a ≤ w) (hν : ∀ᵐ v ∂ν, a ≤ v)
    (h : ℝ → ℝ) (hm : AEMeasurable h μ) (Δ : ℝ≥0) (hcap : ∀ᵐ w ∂μ, |h w| ≤ Δ) :
    ∃ k : ℝ → ℝ, Measurable k ∧ (∀ᵐ v ∂ν, |k v| ≤ Δ) ∧
      (∫ v, k v ∂ν) = (∫ w, h w ∂μ) ∧
      (∫ v, max (k v) 0 ∂ν) ≤ (∫ w, max (h w) 0 ∂μ) ∧
      (∫ v, max (-k v) 0 ∂ν) ≤ (∫ w, max (-h w) 0 ∂μ) ∧
      ∀ t, 0 ≤ t → |correction μ h t - correction ν k t| ≤
        (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
  have : IsFiniteMeasure (π.map Prod.fst) := hπ.1.symm ▸ inferInstanceAs (IsFiniteMeasure μ)
  have : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hfirst := ae_of_ae_map measurable_fst.aemeasurable (p := fun w => a ≤ w) (hπ.1.symm ▸ hμ)
  have hsecond := ae_of_ae_map measurable_snd.aemeasurable (p := fun v => a ≤ v) (hπ.2.symm ▸ hν)
  have hbound := ae_of_ae_map measurable_fst.aemeasurable (p := fun w => |h w| ≤ Δ) (hπ.1.symm ▸ hcap)
  obtain ⟨k, hkm, hkc, hmean, hp, hn, _, htest⟩ :=
    PairedSignedTransport.exists_paired_signed_transport π μ ν hπ h hm Δ hcap
  refine ⟨k, hkm, hkc, hmean, hp, hn, ?_⟩
  intro t ht
  have hleft : Integrable (fun z : ℝ × ℝ => |h z.1| * |kernel t z.1 - kernel t z.2|) π := by
    have hm₁ : Measurable (fun z : ℝ × ℝ => kernel t z.1) := (kernel_measurable t).comp measurable_fst
    have hm₂ : Measurable (fun z : ℝ × ℝ => kernel t z.2) := (kernel_measurable t).comp measurable_snd
    have hh : AEMeasurable (fun z : ℝ × ℝ => h z.1) π :=
      (hπ.1.symm ▸ hm).comp_measurable measurable_fst
    apply Integrable.of_bound
      ((continuous_abs.measurable.comp_aemeasurable hh).mul
        (continuous_abs.measurable.comp (hm₁.sub hm₂)).aemeasurable).aestronglyMeasurable
      ((Δ : ℝ) * 2)
    filter_upwards [hbound, hfirst, hsecond] with z hz hw hv
    have ht₁ : kernel t z.1 ≤ 1 := max_le (by linarith [div_nonneg ht (ha.trans_le hw).le]) zero_le_one
    have ht₂ : kernel t z.2 ≤ 1 := max_le (by linarith [div_nonneg ht (ha.trans_le hv).le]) zero_le_one
    change ‖|h z.1| * |kernel t z.1 - kernel t z.2|‖ ≤ (Δ : ℝ) * 2
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact mul_le_mul hz (abs_le.mpr ⟨by linarith [kernel_nonneg t z.1], by
      linarith [kernel_nonneg t z.2]⟩) (abs_nonneg _) Δ.coe_nonneg
  have hright : Integrable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) π := by
    have hmeas : Measurable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) :=
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
        (measurable_fst.max measurable_snd)
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards [hfirst, hsecond] with z hw hv
    have hmax : 0 < max z.1 z.2 := (ha.trans_le hw).trans_le (le_max_left _ _)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hmax.le)]
    exact (div_le_one hmax).mpr (abs_le.mpr ⟨by linarith [ha.trans_le hw, le_max_right z.1 z.2],
      by linarith [ha.trans_le hv, le_max_left z.1 z.2]⟩)
  calc
    _ ≤ ∫ z, |h z.1| * |kernel t z.1 - kernel t z.2| ∂π :=
      htest _ _ (kernel_integrable μ ha hμ ht) (kernel_integrable ν ha hν ht)
    _ ≤ ∫ z, (Δ : ℝ) * (|z.1-z.2| / max z.1 z.2) ∂π := by
      apply integral_mono_ae hleft (hright.const_mul Δ)
      filter_upwards [hbound, hfirst, hsecond] with z hz hw hv
      exact mul_le_mul hz (kernel_bound ht (ha.trans_le hw) (ha.trans_le hv)) (abs_nonneg _) Δ.coe_nonneg
    _ = _ := integral_const_mul _ _

/-- Correction profiles with a prescribed signed mass and two part budgets. -/
def feasible (μ : Measure ℝ) (Δ : ℝ≥0) (d pos neg : ℝ) : Set (ℝ → ℝ) :=
  {h | AEMeasurable h μ ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
    (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧ (∫ w, max (-h w) 0 ∂μ) ≤ neg}

private noncomputable def corrections (μ : Measure ℝ) (h R : ℝ → ℝ) : Set ℝ :=
  (fun t => |R t + correction μ h t|) '' Ici 0

/-- The attainable worst-case magnitudes with a fixed common residual. -/
noncomputable def errors (μ : Measure ℝ) (Δ : ℝ≥0) (d pos neg : ℝ) (R : ℝ → ℝ) : Set ℝ :=
  (fun h => sSup (corrections μ h R)) '' feasible μ Δ d pos neg

private theorem corrections_nonempty (μ : Measure ℝ) (h R : ℝ → ℝ) :
    (corrections μ h R).Nonempty := ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩

private theorem corrections_bounded (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ}
    (ha : 0 < a) (hμ : ∀ᵐ w ∂μ, a ≤ w) (h R : ℝ → ℝ) (Δ : ℝ≥0)
    (hcap : ∀ᵐ w ∂μ, |h w| ≤ Δ) {M : ℝ} (hR : ∀ t, 0 ≤ t → |R t| ≤ M) :
    BddAbove (corrections μ h R) := by
  refine ⟨M + (Δ : ℝ) * μ.real univ, ?_⟩
  rintro _ ⟨t, (ht : 0 ≤ t), rfl⟩
  have hbound : |correction μ h t| ≤ (Δ : ℝ) * μ.real univ := by
    unfold correction
    have hb : ‖∫ w, h w * kernel t w ∂μ‖ ≤ (Δ : ℝ) * μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hμ, hcap] with w hw hc
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg t w)]
      have hk : kernel t w ≤ 1 := max_le (by linarith [div_nonneg ht (ha.trans_le hw).le]) zero_le_one
      simpa using mul_le_mul hc hk (kernel_nonneg t w) Δ.coe_nonneg
    simpa only [Real.norm_eq_abs, kernel] using hb
  exact (abs_add_le _ _).trans (add_le_add (hR t ht) hbound)

private theorem errors_below (μ : Measure ℝ) (Δ : ℝ≥0) (d pos neg : ℝ) (R : ℝ → ℝ)
    (hb : ∀ h ∈ feasible μ Δ d pos neg, BddAbove (corrections μ h R)) :
    BddBelow (errors μ Δ d pos neg R) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact (abs_nonneg (R 0 + correction μ h 0)).trans (le_csSup (hb h hh) ⟨0, mem_Ici.mpr le_rfl, rfl⟩)

/-- The optimal correction error is stable without requiring an attained infimum. -/
theorem infimal_error_stability (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (ℝ × ℝ)) (hπ : IsCoupling π μ ν) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ᵐ w ∂μ, a ≤ w) (hν : ∀ᵐ v ∂ν, a ≤ v)
    (Δ : ℝ≥0) (d pos neg : ℝ) (hf : (feasible μ Δ d pos neg).Nonempty)
    (R : ℝ → ℝ) {M : ℝ} (hR : ∀ t, 0 ≤ t → |R t| ≤ M) :
    |sInf (errors μ Δ d pos neg R) - sInf (errors ν Δ d pos neg R)| ≤
      (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
  let E := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
  have hswap : IsCoupling (π.map Prod.swap) ν μ :=
    ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2,
     by rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1⟩
  have hcost : (∫ z, |z.1-z.2| / max z.1 z.2 ∂(π.map Prod.swap)) =
      ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
    have hmeas : Measurable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) :=
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
        (measurable_fst.max measurable_snd)
    rw [integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]
    change (∫ z : ℝ × ℝ, |z.2-z.1| / max z.2 z.1 ∂π) = _
    congr 1
    funext z
    rw [abs_sub_comm, max_comm]
  have oneWay {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
      (coupling : Measure (ℝ × ℝ)) (hc : IsCoupling coupling P Q)
      (hP : ∀ᵐ w ∂P, a ≤ w) (hQ : ∀ᵐ w ∂Q, a ≤ w)
      (hcost' : (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂coupling = E)
      (h : ℝ → ℝ) (hh : h ∈ feasible P Δ d pos neg) :
      ∃ k ∈ feasible Q Δ d pos neg, sSup (corrections Q k R) ≤ sSup (corrections P h R) + E := by
    obtain ⟨k, hkm, hkc, hmean, hp, hn, ht⟩ :=
      exists_uniform_survival_transport P Q coupling hc ha hP hQ h hh.1 Δ hh.2.1
    refine ⟨k, ⟨hkm.aemeasurable, hkc, hmean.trans hh.2.2.1, hp.trans hh.2.2.2.1, hn.trans hh.2.2.2.2⟩, ?_⟩
    apply csSup_le (corrections_nonempty Q k R)
    rintro _ ⟨t, (ht0 : 0 ≤ t), rfl⟩
    have hsup := le_csSup (corrections_bounded P ha hP h R Δ hh.2.1 hR) ⟨t, ht0, rfl⟩
    have hδ := ht t ht0
    rw [hcost'] at hδ
    calc
      _ = |(R t + correction P h t) - (correction P h t - correction Q k t)| := by ring_nf
      _ ≤ |R t + correction P h t| + |correction P h t - correction Q k t| := abs_sub _ _
      _ ≤ _ := add_le_add hsup hδ
  have hforward := oneWay π hπ hμ hν rfl
  have hreverse := oneWay (π.map Prod.swap) hswap hν hμ (by rw [hcost])
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk, _⟩ := hforward h hh
  have hleft := errors_below μ Δ d pos neg R
    (fun g hg => corrections_bounded μ ha hμ g R Δ hg.2.1 hR)
  have hright := errors_below ν Δ d pos neg R
    (fun g hg => corrections_bounded ν ha hν g R Δ hg.2.1 hR)
  have einfr : sInf (errors ν Δ d pos neg R) - E ≤ sInf (errors μ Δ d pos neg R) := by
    apply le_csInf (s := errors μ Δ d pos neg R) ⟨_, h, hh, rfl⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hjle⟩ := hforward g hg
    have hle := csInf_le hright ⟨j, hj, rfl⟩
    linarith
  have einfl : sInf (errors μ Δ d pos neg R) - E ≤ sInf (errors ν Δ d pos neg R) := by
    apply le_csInf (s := errors ν Δ d pos neg R) ⟨_, k, hk, rfl⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hjle⟩ := hreverse g hg
    have hle := csInf_le hleft ⟨j, hj, rfl⟩
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CostTransport.GlobalSurvivalQuantization
