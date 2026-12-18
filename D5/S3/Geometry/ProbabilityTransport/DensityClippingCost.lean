/- GID: D5/S3/Geometry/ProbabilityTransport/DensityClippingCost
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/DensityClippingCost
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Pairwise clipping cost is controlled by the difference of the two densities. -/

import D5.S3.Geometry.ProbabilityTransport.CostCoupling
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Clipping probability laws with a common reference measure
-/

namespace CostTransport

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem weighted_displacement_identity (P : Measure ℝ)
    {p q f T : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hfp : Integrable (fun x => p x * f x) P)
    (hfq : Integrable (fun x => q x * f x) P)
    (hTp : Integrable (fun x => p x * f (T x)) P)
    (hTq : Integrable (fun x => q x * f (T x)) P) :
    let μ := P.withDensity (fun x => ENNReal.ofReal (p x))
    let ν := P.withDensity (fun x => ENNReal.ofReal (q x))
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) -
        ((∫ x, f (T x) ∂μ) - (∫ x, f (T x) ∂ν)) =
      ∫ x, (p x - q x) * (f x - f (T x)) ∂P := by
  dsimp only
  have hchange (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
      (g : ℝ → ℝ) :
      (∫ x, g x ∂(P.withDensity (fun x => ENNReal.ofReal (w x)))) =
        ∫ x, w x * g x ∂P := by
    have hm : Measurable (fun x => ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hw
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul])
  rw [hchange p hp hp0 f, hchange q hq hq0 f,
    hchange p hp hp0 (fun x => f (T x)), hchange q hq hq0 (fun x => f (T x)),
    ← integral_sub hfp hfq, ← integral_sub hTp hTq]
  have hi : Integrable (fun x => p x * f x - q x * f x) P := hfp.sub hfq
  have hj : Integrable (fun x => p x * f (T x) - q x * f (T x)) P := hTp.sub hTq
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

private theorem displacement_integral_le {P : Measure ℝ} {p q f : ℝ → ℝ} {R : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    (hi : Integrable (fun x => (p x - q x) * (f x - f (min x R))) P)
    (hj : Integrable (fun x => |p x - q x| * max (x - R) 0) P) :
    (∫ x, (p x - q x) * (f x - f (min x R)) ∂P) ≤
      ∫ x, |p x - q x| * max (x - R) 0 ∂P := by
  apply integral_mono_ae hi hj
  refine Filter.Eventually.of_forall fun x => (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (hf x (min x R)).trans
  by_cases hx : x ≤ R
  · rw [min_eq_left hx, sub_self, abs_zero]
    exact le_max_right _ _
  · rw [min_eq_right (le_of_not_ge hx), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
    exact le_max_left _ _


private theorem density_bounded_mul_integrable {P : Measure ℝ} {p f : ℝ → ℝ} {B : ℝ}
    (hp : Measurable p) (hf : Measurable f) (hfi : Integrable f P)
    (hb : ∀ᵐ x ∂P, |p x| ≤ B) :
    Integrable (fun x => p x * f x) P := by
  apply (hfi.abs.const_mul B).mono' (hp.mul hf).aestronglyMeasurable
  filter_upwards [hb] with x hx
  simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))

private theorem integrable_lipschitz_test {P : Measure ℝ} [IsFiniteMeasure P]
    {f : ℝ → ℝ} (hm : Integrable (fun x : ℝ => |x|) P)
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) : Integrable f P := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by
    intro x y
    simpa [Real.dist_eq] using hf x y)
  apply (hm.add (integrable_const |f 0|)).mono' hl.continuous.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, ← sub_add_cancel (f x) (f 0)]
    apply (abs_add_le _ _).trans
    have h := hf x 0
    simpa only [sub_zero, Pi.add_apply] using add_le_add_left h |f 0|

private theorem finite_moment_withDensity {P : Measure ℝ} {p : ℝ → ℝ} {B : ℝ}
    (hm : Integrable (fun x : ℝ => |x|) P) (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hb : ∀ᵐ x ∂P, |p x| ≤ B) :
    Integrable (fun x : ℝ => |x|) (P.withDensity (fun x => ENNReal.ofReal (p x))) := by
  have hmp : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp
  apply (integrable_withDensity_iff hmp
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  have h := density_bounded_mul_integrable hp
    (continuous_abs.measurable : Measurable (fun x : ℝ => |x|)) hm hb
  exact h.congr (Filter.Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hp0 x), mul_comm])

private theorem potential_difference_le_cost {μ ν : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hLip : ∀ x y, |f x - f y| ≤ |x - y|)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) ≤
      CostTransport.wassersteinCostCoupling (fun x y : ℝ => |x - y|) μ ν := by
  unfold CostTransport.wassersteinCostCoupling
  refine le_iInf fun π => le_iInf fun hπ => ?_
  have : IsFiniteMeasure π := ⟨by
    have h := congrArg (fun m : Measure ℝ => m univ) hπ.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    rw [h]
    exact measure_lt_top μ univ⟩
  have h1 : Integrable (fun z : ℝ × ℝ => f z.1) π := by
    rw [← hπ.1] at hμ
    exact hμ.comp_measurable measurable_fst
  have h2 : Integrable (fun z : ℝ × ℝ => f z.2) π := by
    rw [← hπ.2] at hν
    exact hν.comp_measurable measurable_snd
  rw [← hπ.1, ← hπ.2,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, ← integral_sub h1 h2]
  have h : Integrable (fun z : ℝ × ℝ => max (f z.1 - f z.2) 0) π :=
    (h1.sub h2).sup (integrable_const 0)
  calc
    _ ≤ ENNReal.ofReal (∫ z : ℝ × ℝ, max (f z.1 - f z.2) 0 ∂π) := by
      apply ENNReal.ofReal_le_ofReal
      exact integral_mono (h1.sub h2) h (fun _ => le_max_left _ _)
    _ = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (max (f z.1 - f z.2) 0) ∂π :=
      ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun _ => le_max_right _ _)
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      exact max_le ((le_abs_self _).trans (hLip _ _)) (abs_nonneg _)

/-- Clipping both readouts at the same threshold charges only their difference
of densities against the reference excess. -/
theorem coupling_clipping_density_difference (P : Measure ℝ) [IsProbabilityMeasure P]
    (hm : Integrable (fun x : ℝ => |x|) P) (p q : ℝ → ℝ) (R B : ℝ)
    (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpb : ∀ᵐ x ∂P, |p x| ≤ B) (hqb : ∀ᵐ x ∂P, |q x| ≤ B)
    [IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (p x)))]
    [IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (q x)))] :
    let μ := P.withDensity (fun x => ENNReal.ofReal (p x))
    let ν := P.withDensity (fun x => ENNReal.ofReal (q x))
    let T := fun x => min x R
    let c := fun x y : ℝ => |x - y|
    CostTransport.wassersteinCostCoupling c μ ν ≤
      CostTransport.wassersteinCostCoupling c (μ.map T) (ν.map T) +
        ENNReal.ofReal (∫ x, |p x - q x| * max (x - R) 0 ∂P) := by
  dsimp only
  let μ := P.withDensity (fun x => ENNReal.ofReal (p x))
  let ν := P.withDensity (fun x => ENNReal.ofReal (q x))
  let T := fun x : ℝ => min x R
  let c := fun x y : ℝ => |x - y|
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hν : IsProbabilityMeasure ν := inferInstance
  have hT : Measurable T := measurable_id.min measurable_const
  have hμT : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hμ
  have hμm := finite_moment_withDensity hm hp hp0 hpb
  have hνm := finite_moment_withDensity hm hq hq0 hqb
  have hCost := CostTransport.wassersteinCostCoupling_le_dual c
    (fun x y => abs_nonneg _) (fun x => by simp [c])
    (fun x y => abs_sub_comm _ _) (fun x y z => abs_sub_le x y z)
    (by unfold c; fun_prop) (by simp [c, Real.dist_eq]) μ ν 0
    (by simpa only [c, sub_zero] using hμm) (by simpa only [c, sub_zero] using hνm)
  apply hCost.trans
  unfold CostTransport.wassersteinCost
  refine iSup_le fun f => iSup_le fun hf => ?_
  have hfLip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by
    intro x y
    simpa [c, Real.dist_eq] using hf x y)
  have hTm (P' : Measure ℝ) [IsFiniteMeasure P'] (h : Integrable (fun x : ℝ => |x|) P') :
      Integrable (fun x => f (T x)) P' := by
    apply ((h.add (integrable_const |R|)).add (integrable_const |f 0|)).mono'
      (hfLip.continuous.measurable.comp hT).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖f (min x R)‖ ≤ |x| + |R| + |f 0|
      rw [Real.norm_eq_abs, ← sub_add_cancel (f (min x R)) (f 0)]
      have h'f := hf (min x R) 0
      simp only [c, sub_zero] at h'f
      calc
        _ ≤ |f (min x R) - f 0| + |f 0| := abs_add_le _ _
        _ ≤ |min x R| + |f 0| := add_le_add_left h'f _
        _ ≤ _ := by
          apply add_le_add_left
          by_cases hx : x ≤ R
          · rw [min_eq_left hx]
            exact le_add_of_nonneg_right (abs_nonneg _)
          · rw [min_eq_right (le_of_not_ge hx)]
            exact le_add_of_nonneg_left (abs_nonneg _)
  have hfi := integrable_lipschitz_test hm hf
  have hti := hTm P hm
  have hfp := density_bounded_mul_integrable hp hfLip.continuous.measurable hfi hpb
  have hfq := density_bounded_mul_integrable hq hfLip.continuous.measurable hfi hqb
  have hTp := density_bounded_mul_integrable hp (hfLip.continuous.measurable.comp hT) hti hpb
  have hTq := density_bounded_mul_integrable hq (hfLip.continuous.measurable.comp hT) hti hqb
  have hD := weighted_displacement_identity P hp hq hp0 hq0 hfp hfq hTp hTq
  have hpd : ∀ᵐ x ∂P, |p x - q x| ≤ 2 * B := by
    filter_upwards [hpb, hqb] with x hx hy
    exact (abs_sub _ _).trans (by linarith)
  have hxI : Integrable (fun x : ℝ => x) P := hm.mono' measurable_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => le_of_eq (Real.norm_eq_abs x))
  have hmaxI : Integrable (fun x => max (x - R) 0) P :=
    (hxI.sub (integrable_const R)).sup (integrable_const 0)
  have hj : Integrable (fun x => |p x - q x| * max (x - R) 0) P :=
    density_bounded_mul_integrable (by fun_prop) (by fun_prop) hmaxI <|
       hpd.mono (fun _ hx => by simpa only [abs_abs] using hx)
  have hi : Integrable (fun x => (p x - q x) * (f x - f (T x))) P :=
    (((hfp.sub hfq).sub (hTp.sub hTq))).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hbound := displacement_integral_le hf hi hj
  have hfμT := (integrable_map_measure hfLip.continuous.measurable.aestronglyMeasurable
    hT.aemeasurable).2 (hTm μ hμm)
  have hfνT := (integrable_map_measure hfLip.continuous.measurable.aestronglyMeasurable
    hT.aemeasurable).2 (hTm ν hνm)
  have hcl := potential_difference_le_cost hfLip.continuous.measurable hf hfμT hfνT
  rw [integral_map hT.aemeasurable hfLip.continuous.measurable.aestronglyMeasurable,
    integral_map hT.aemeasurable hfLip.continuous.measurable.aestronglyMeasurable] at hcl
  dsimp only at hD
  change ENNReal.ofReal ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) ≤ _
  calc
    _ ≤ ENNReal.ofReal (((∫ x, f (T x) ∂μ) - ∫ x, f (T x) ∂ν) +
        ∫ x, |p x - q x| * max (x - R) 0 ∂P) :=
      ENNReal.ofReal_le_ofReal (by
        change (∫ x, f x ∂μ) - (∫ x, f x ∂ν) -
          ((∫ x, f (T x) ∂μ) - ∫ x, f (T x) ∂ν) = _ at hD
        linarith [hD, hbound])
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add_left hcl _)

end


end CostTransport
