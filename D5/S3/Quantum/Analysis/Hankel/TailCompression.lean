/- GID: D5/S3/Quantum/Analysis/Hankel/TailCompression
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lebesgue translation, zero extension and compression on the actual right tail. -/

import D5.S3.Quantum.Analysis.Hankel.ExponentialSeries
import D5.S3.Quantum.Analysis.Hankel.IntegralKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Restriction, extension and translation of the positive-half-line operator. -/

section

open MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

abbrev tailMeasure (r : ℝ) : Measure ℝ := volume.restrict (Ioi r)
abbrev Tail (r : ℝ) := Lp ℂ 2 (tailMeasure r)

private theorem translate_preserving (r a : ℝ) :
    MeasurePreserving (fun x : ℝ => x + a) (tailMeasure r) (tailMeasure (r + a)) := by
  let h := measurePreserving_add_right (volume : Measure ℝ) a
  refine ⟨h.measurable, ?_⟩
  have pre : (fun x : ℝ => x + a) ⁻¹' (Ioi (r + a)) = Ioi r := by
    ext x
    exact add_lt_add_iff_right a
  rw [tailMeasure, tailMeasure, ← pre, ← Measure.restrict_map h.measurable measurableSet_Ioi, h.map_eq]

def tailTranslate (r : ℝ) : Tail r →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + r) (by simpa using translate_preserving 0 r)

def tailUntranslate (r : ℝ) : H →ₗᵢ[ℂ] Tail r :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - r)
    (by simpa only [sub_eq_add_neg, add_neg_cancel] using translate_preserving r (-r))

theorem tailTranslate_untranslate (r : ℝ) (u : H) :
    tailTranslate r (tailUntranslate r u) = u := by
  apply Lp.ext
  have hshift : MeasurePreserving (fun x : ℝ => x + r) μ (tailMeasure r) := by
    simpa using translate_preserving 0 r
  filter_upwards [Lp.coeFn_compMeasurePreserving (tailUntranslate r u) hshift,
    hshift.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u
      (show MeasurePreserving (fun x : ℝ => x - r) (tailMeasure r) μ from by
        simpa only [sub_eq_add_neg, add_neg_cancel] using translate_preserving r (-r)))] with x h₁ h₂
  calc
    _ = (tailUntranslate r u) (x + r) := h₁
    _ = u ((x + r) - r) := h₂
    _ = u x := by rw [add_sub_cancel_right]

private theorem tail_submeasure_eq (r : ℝ) (hr : 0 ≤ r) : μ.restrict (Ioi r) = tailMeasure r := by
  change (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi r) = volume.restrict (Ioi r)
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr)]

private theorem tailIndicator_memLp (r : ℝ) (hr : 0 ≤ r) (v : Tail r) :
    MemLp ((Ioi r).indicator (v : ℝ → ℂ)) 2 μ := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet, tail_submeasure_eq r hr]
  exact Lp.memLp v

def tailExtend (r : ℝ) (hr : 0 ≤ r) : Tail r →ₗᵢ[ℂ] H where
  toFun v := (tailIndicator_memLp r hr v).toLp _
  map_add' v w := by
    have h : ∀ᵐ x ∂μ.restrict (Ioi r), (v + w : Tail r) x = v x + w x := by
      rw [tail_submeasure_eq r hr]
      exact Lp.coeFn_add v w
    apply Lp.ext
    filter_upwards [(tailIndicator_memLp r hr (v + w)).coeFn_toLp,
      Lp.coeFn_add ((tailIndicator_memLp r hr v).toLp _) ((tailIndicator_memLp r hr w).toLp _),
      (tailIndicator_memLp r hr v).coeFn_toLp, (tailIndicator_memLp r hr w).coeFn_toLp,
      ae_imp_of_ae_restrict h] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    by_cases hx : x ∈ Ioi r
    · simpa only [indicator_of_mem hx] using h₅ hx
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c v := by
    have h : ∀ᵐ x ∂μ.restrict (Ioi r), (c • v : Tail r) x = c • v x := by
      rw [tail_submeasure_eq r hr]
      exact Lp.coeFn_smul c v
    apply Lp.ext
    filter_upwards [(tailIndicator_memLp r hr (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((tailIndicator_memLp r hr v).toLp _),
      (tailIndicator_memLp r hr v).coeFn_toLp,
      ae_imp_of_ae_restrict h] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃]
    by_cases hx : x ∈ Ioi r
    · simpa only [indicator_of_mem hx] using h₄ hx
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' v := by
    change ‖(tailIndicator_memLp r hr v).toLp ((Ioi r).indicator (v : ℝ → ℂ))‖ = ‖v‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
      tail_submeasure_eq r hr, Lp.norm_def]

private theorem tailExtend_ae (r : ℝ) (hr : 0 ≤ r) (v : Tail r) :
    (tailExtend r hr v : ℝ → ℂ) =ᵐ[μ] (Ioi r).indicator (v : ℝ → ℂ) :=
  (tailIndicator_memLp r hr v).coeFn_toLp

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem restricted_tail_eq (r : ℝ) (hr : 0 ≤ r) : μ.restrict (Ioi r) = tailMeasure r :=
  Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr)

private theorem tailRestrict_memLp (r : ℝ) (hr : 0 ≤ r) (u : H) :
    MemLp (u : ℝ → ℂ) 2 (tailMeasure r) := by
  rw [← restricted_tail_eq r hr]
  exact (Lp.memLp u).restrict _

private def tailRestrictFun (r : ℝ) (hr : 0 ≤ r) (u : H) : Tail r :=
  (tailRestrict_memLp r hr u).toLp u

private theorem tailRestrictFun_ae (r : ℝ) (hr : 0 ≤ r) (u : H) :
    (tailRestrictFun r hr u : ℝ → ℂ) =ᵐ[tailMeasure r] (u : ℝ → ℂ) :=
  (tailRestrict_memLp r hr u).coeFn_toLp

private theorem restrict_tail_ae {r : ℝ} (hr : 0 ≤ r) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂tailMeasure r, p x := by
  rw [← restricted_tail_eq r hr]
  exact ae_restrict_of_ae hp

def tailRestrict (r : ℝ) (hr : 0 ≤ r) : H →L[ℂ] Tail r :=
  ({ toFun := tailRestrictFun r hr
     map_add' := fun u v => by
       apply Lp.ext
       filter_upwards [tailRestrictFun_ae r hr (u + v), tailRestrictFun_ae r hr u,
         tailRestrictFun_ae r hr v, Lp.coeFn_add (tailRestrictFun r hr u) (tailRestrictFun r hr v),
         restrict_tail_ae hr (Lp.coeFn_add u v)] with x h₁ h₂ h₃ h₄ h₅
       simp only [Pi.add_apply] at h₄ h₅
       rw [h₁, h₄, h₂, h₃, h₅]
     map_smul' := fun c u => by
       apply Lp.ext
       filter_upwards [tailRestrictFun_ae r hr (c • u), tailRestrictFun_ae r hr u,
         Lp.coeFn_smul c (tailRestrictFun r hr u), restrict_tail_ae hr (Lp.coeFn_smul c u)]
         with x h₁ h₂ h₃ h₄
       simp only [Pi.smul_apply] at h₃ h₄
       rw [RingHom.id_apply, h₁, h₃, h₂, h₄] } : H →ₗ[ℂ] Tail r).mkContinuous 1 fun u => by
    change ‖(tailRestrict_memLp r hr u).toLp u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def, ← restricted_tail_eq r hr]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)

private theorem tailRestrict_ae (r : ℝ) (hr : 0 ≤ r) (u : H) :
    (tailRestrict r hr u : ℝ → ℂ) =ᵐ[tailMeasure r] (u : ℝ → ℂ) :=
  tailRestrictFun_ae r hr u

private theorem tailExtend_adjoint (r : ℝ) (hr : 0 ≤ r) :
    (tailExtend r hr).toContinuousLinearMap.adjoint = tailRestrict r hr := by
  ext1 u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (Ioi r).indicator (fun t => ⟪v t, u t⟫_ℂ) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [tailExtend_ae r hr v] with x hx
      change ⟪tailExtend r hr v x, u x⟫_ℂ = _
      rw [hx]
      by_cases hs : x ∈ Ioi r
      · rw [indicator_of_mem hs, indicator_of_mem hs]
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, inner_zero_left]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, restricted_tail_eq r hr]
      apply integral_congr_ae
      filter_upwards [tailRestrict_ae r hr u] with x hx
      rw [hx]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def rightTailCompression (r : ℝ) (hr : 0 ≤ r) : Tail r →L[ℂ] Tail r :=
  ((tailExtend r hr).toContinuousLinearMap.adjoint.comp (shiftedOperator 0)).comp
    (tailExtend r hr).toContinuousLinearMap

private theorem shift_integral_eq (r : ℝ) (hr : 0 ≤ r) (v : Tail r) (x : ℝ) :
    (∫ y, (kernel (x + y) : ℂ) * tailExtend r hr v y ∂μ) =
      ∫ y, (kernel (x + y) : ℂ) * v y ∂tailMeasure r := by
  calc
    _ = ∫ y, (Ioi r).indicator (fun t => (kernel (x + t) : ℂ) * v t) y ∂μ := by
      apply integral_congr_ae
      filter_upwards [tailExtend_ae r hr v] with y hy
      rw [hy]
      by_cases hs : y ∈ Ioi r
      · rw [indicator_of_mem hs, indicator_of_mem hs]
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi]
      rw [show μ.restrict (Ioi r) = tailMeasure r from
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr)]

private theorem rightTailCompression_ae (r : ℝ) (hr : 0 ≤ r) (v : Tail r) :
    (rightTailCompression r hr v : ℝ → ℂ) =ᵐ[tailMeasure r] fun x =>
      ∫ y, (kernel (x + y) : ℂ) * v y ∂tailMeasure r := by
  unfold rightTailCompression
  rw [tailExtend_adjoint]
  let u := tailExtend r hr v
  have h := shiftedOperator_ae_eq_kernel 0 le_rfl u
  have ht : ∀ᵐ x ∂tailMeasure r,
      shiftedOperator 0 u x = ∫ y, (kernel (2 * 0 + x + y) : ℂ) * u y ∂μ := by
    rw [show tailMeasure r = μ.restrict (Ioi r) from
      (Measure.restrict_restrict_of_subset (μ := volume) (Ioi_subset_Ioi hr)).symm]
    exact ae_restrict_of_ae h
  filter_upwards [tailRestrict_ae r hr (shiftedOperator 0 u), ht] with x hx ht'
  change tailRestrict r hr (shiftedOperator 0 u) x = _
  rw [hx, ht']
  simpa only [mul_zero, zero_add] using shift_integral_eq r hr v x

theorem rightTailCompression_translated (r : ℝ) (hr : 0 ≤ r) (u : H) :
    tailTranslate r (rightTailCompression r hr (tailUntranslate r u)) = shiftedOperator r u := by
  apply Lp.ext
  have hshift : MeasurePreserving (fun x : ℝ => x + r) μ (tailMeasure r) := by
    simpa using translate_preserving 0 r
  have hback : MeasurePreserving (fun x : ℝ => x - r) (tailMeasure r) μ := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using translate_preserving r (-r)
  let v := tailUntranslate r u
  filter_upwards [Lp.coeFn_compMeasurePreserving (rightTailCompression r hr v) hshift,
    hshift.quasiMeasurePreserving.ae (rightTailCompression_ae r hr v),
    shiftedOperator_ae_eq_kernel r hr u] with x hout hcomp hker
  change tailTranslate r (rightTailCompression r hr v) x = _
  change tailTranslate r (rightTailCompression r hr v) x = rightTailCompression r hr v (x + r) at hout
  rw [hout, hker]
  change rightTailCompression r hr v (x + r) = _
  rw [hcomp]
  calc
    _ = ∫ y, (kernel (x + r + (y + r)) : ℂ) * v (y + r) ∂μ := by
      exact (hshift.integral_comp (measurableEmbedding_addRight r) _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hshift.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hback)] with y hy
      change v (y + r) = u ((y + r) - r) at hy
      rw [hy, add_sub_cancel_right]
      congr 3
      ring

end
end D5.S3.Quantum.Analysis.Hankel

end
