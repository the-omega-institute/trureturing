/- GID: D5/S3/Geometry/ProbabilityTransport/SignedResidualTailCheck
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/SignedResidualTailCheck
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A separated sign split reduces the absolute survival tail to two tests. -/

import D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival
import Mathlib.Analysis.Convex.Jensen

/-! # Two thresholds for a signed residual tail

Convexity below the sign split and the bounds above it turn the uniform absolute
tolerance into a boundary test and a test at a reciprocal-weighted minimum.
-/

namespace CostTransport.SignedResidualTailCheck

open MeasureTheory Set Filter
open scoped ENNReal
open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)
open CostTransport.InfiniteReciprocalSurvival
  (weighted weighted_correction_eq interior_weighted_quantile)

private noncomputable def kernel (t w : ℝ) : ℝ := max (1 - t / w) 0

private theorem tail_convex (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c a : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hlo : ∀ᵐ w ∂Q, w ≤ a → 0 ≤ g w) :
    ConvexOn ℝ (Icc c a) (correction Q g) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  let t := u * x + v * y
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg hu (hc.le.trans hx.1))
    (mul_nonneg hv (hc.le.trans hy.1))
  have hta : t ≤ a := by
    calc
      t ≤ u * a + v * a := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
        (mul_le_mul_of_nonneg_left hy.2 hv)
      _ = a := by rw [← add_mul, huv, one_mul]
  have hi (z : ℝ) (hz : 0 ≤ z) : Integrable (fun w => g w * kernel z w) Q :=
    weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw) hz
  change (∫ w, g w * kernel t w ∂Q) ≤
    u * (∫ w, g w * kernel x w ∂Q) + v * (∫ w, g w * kernel y w ∂Q)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x (hc.le.trans hx.1)).const_mul _) ((hi y (hc.le.trans hy.1)).const_mul _)]
  refine integral_mono_ae (hi t ht0)
    (((hi x (hc.le.trans hx.1)).const_mul _).add ((hi y (hc.le.trans hy.1)).const_mul _)) ?_
  filter_upwards [hQ, hlo] with w hw hsign
  have hwpos := hc.trans_le hw
  have haff : 1 - t / w = u * (1 - x / w) + v * (1 - y / w) := by
    dsimp [t]
    rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  by_cases hwa : w ≤ a
  · have hbound : kernel t w ≤ u * kernel x w + v * kernel y w := by
      apply max_le
      · rw [haff]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
      · exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _))
    calc
      _ ≤ g w * (u * kernel x w + v * kernel y w) :=
        mul_le_mul_of_nonneg_left hbound (hsign hwa)
      _ = _ := by ring
  · have hwa' := (le_of_not_ge hwa : a ≤ w)
    have hlin {z : ℝ} (hz : z ≤ w) : kernel z w = 1 - z / w :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hwpos).mpr hz))
    rw [hlin (hta.trans hwa'), hlin (hx.2.trans hwa'), hlin (hy.2.trans hwa'), haff]
    ring_nf
    exact le_rfl

/-- A nonpositive density beyond the cutoff keeps the residual between its cutoff value and zero. -/
theorem tail_after_cutoff (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c a : ℝ} (hc : 0 < c) (hca : c ≤ a) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hhi : ∀ᵐ w ∂Q, a < w → g w ≤ 0) :
    ∀ t ≥ a, correction Q g a ≤ correction Q g t ∧ correction Q g t ≤ 0 := by
  intro t ht
  have hi (z : ℝ) (hz : 0 ≤ z) : Integrable (fun w => g w * kernel z w) Q :=
    weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw) hz
  have ha0 := hc.le.trans hca
  constructor
  · refine integral_mono_ae (hi a ha0) (hi t (ha0.trans ht)) ?_
    filter_upwards [hQ, hhi] with w hw hsign
    have hwpos := hc.trans_le hw
    by_cases hwa : a < w
    · apply mul_le_mul_of_nonpos_left ?_ (hsign hwa)
      exact max_le_max_right _ (sub_le_sub_left (div_le_div_of_nonneg_right ht hwpos.le) _)
    · have hz : kernel a w = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hwpos).mpr (by simpa using le_of_not_gt hwa)))
      have hz' : kernel t w = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hwpos).mpr
          (by simpa using (le_of_not_gt hwa).trans ht)))
      change g w * kernel a w ≤ g w * kernel t w
      rw [hz, hz']
  · apply integral_nonpos_of_ae
    filter_upwards [hQ, hhi] with w hw hsign
    have hwpos := hc.trans_le hw
    by_cases hwa : a < w
    · exact mul_nonpos_of_nonpos_of_nonneg (hsign hwa) (le_max_right _ _)
    · have hz : kernel t w = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hwpos).mpr
          (by simpa using (le_of_not_gt hwa).trans ht)))
      change g w * kernel t w ≤ 0
      rw [hz, mul_zero]

open CostTransport.SeparatedSurvivalResidual (residual_affine)

private noncomputable def lowLaw (Q : Measure ℝ) (g : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  weighted (Q.restrict (Iic a)) g

/-- Above a positive lower bound, reciprocal weighting preserves integrability. -/
theorem reciprocal_integrable (Q : Measure ℝ) (g : ℝ → ℝ)
    (hg : Integrable g Q) {c : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) :
    Integrable (fun w => g w / w) Q := by
  simp only [div_eq_mul_inv]
  refine hg.mul_bdd (c := c⁻¹) measurable_inv.aestronglyMeasurable ?_
  filter_upwards [hQ] with w hw
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hw))]
  exact (inv_le_inv₀ (hc.trans_le hw) hc).mpr hw

private theorem split_residual_objective (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c a t : ℝ} (hc : 0 < c) (hca : c ≤ a) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hlo : ∀ᵐ w ∂Q, w ≤ a → 0 ≤ g w) (ht : t ∈ Icc c a) :
    correction Q g t = (lowLaw Q g a).stopLoss t +
      (∫ w in Ioi a, g w ∂Q) + t * (-(∫ w in Ioi a, w⁻¹ * g w ∂Q)) := by
  let P := Q.restrict (Iic a)
  let N := Q.restrict (Ioi a)
  have hSplit : correction Q g t = correction P g t + correction N g t := by
    unfold correction
    have ha := integral_add_compl (measurableSet_Iic (a := a))
      (weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw) (hc.le.trans ht.1))
    simpa only [kernel, P, N, compl_Iic] using ha.symm
  have hN : ∀ᵐ w ∂N, a ≤ w :=
    (ae_restrict_mem (μ := Q) (s := Ioi a) measurableSet_Ioi).mono fun _ hw => hw.le
  have hP : ∀ᵐ w ∂P, 0 < w ∧ 0 ≤ g w := by
    filter_upwards [ae_restrict_of_ae hQ (s := Iic a), ae_restrict_of_ae hlo (s := Iic a),
      ae_restrict_mem (μ := Q) (s := Iic a) measurableSet_Iic] with w hw hs ha
    exact ⟨hc.trans_le hw, hs ha⟩
  have hlow : (lowLaw Q g a).stopLoss t = correction P g t := by
    let hm : AEMeasurable g P := hg.restrict.aemeasurable
    let g' := hm.mk g
    have heq : g =ᵐ[P] g' := hm.ae_eq_mk
    have hρ : lowLaw Q g a = weighted P g' := by
      unfold lowLaw weighted
      apply withDensity_congr_ae
      filter_upwards [heq] with w hw
      rw [hw]
    rw [hρ, weighted_correction_eq P g' hm.measurable_mk]
    · apply integral_congr_ae
      filter_upwards [heq] with w hw
      rw [hw]
    · filter_upwards [hP, heq] with w hw he
      exact ⟨hw.1, he ▸ hw.2⟩
  rw [hSplit, ← hlow, residual_affine N g hg.restrict (hc.trans_le hca) ht.2 hN]
  dsimp only [N]
  ring

open CostTransport.ReciprocalMomentCorrection (quantile_mem)
open CostTransport.OneSidedSurvivalCorrection (quantile_tail_bounds)

private theorem finite_hinge_crossing (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a) (hb : 0 ≤ b)
    (hs : ∀ᵐ w ∂μ, w ∈ Icc c a) :
    ∃ q ∈ Icc c a, μ.real (Ioi q) ≤ b ∧ (q = c ∨ b ≤ μ.real (Ici q)) ∧
      ∀ t ∈ Icc c a, μ.stopLoss q + b * q ≤ μ.stopLoss t + b * t := by
  have hi : Integrable (fun w : ℝ => w) μ := Integrable.of_bound aestronglyMeasurable_id a
    (hs.mono fun w hw => (Real.norm_of_nonneg (hc.le.trans hw.1)).trans_le hw.2)
  by_cases hb0 : b = 0
  · subst b
    have hm : μ (Ioi a) = 0 := by
      simpa only [Ioi, not_le] using ae_iff.mp (hs.mono fun _ hw => hw.2)
    have hzero : μ.stopLoss a = 0 :=
      integral_eq_zero_of_ae (hs.mono fun _ hw => max_eq_right (sub_nonpos.mpr hw.2))
    refine ⟨a, right_mem_Icc.mpr hca, by simp [Measure.real, hm],
      Or.inr ENNReal.toReal_nonneg, fun t _ => ?_⟩
    simpa [hzero] using (Measure.stopLoss_nonneg (μ := μ) t)
  by_cases hbm : μ.real univ ≤ b
  · refine ⟨c, left_mem_Icc.mpr hca, (measureReal_mono (subset_univ _)).trans hbm,
      Or.inl rfl, fun t ht => ?_⟩
    have hOrigin : μ.stopLoss c = ∫ w, w-c ∂μ := by
      apply integral_congr_ae
      exact hs.mono fun _ hw => max_eq_left (sub_nonneg.mpr hw.1)
    have hbound : (∫ w, w-t ∂μ) ≤ μ.stopLoss t := by
      refine integral_mono (hi.sub (integrable_const _)) (μ.stopLoss_integrable hi t) ?_
      exact fun _ => le_max_left _ _
    rw [hOrigin, integral_sub hi (integrable_const _)]
    rw [integral_sub hi (integrable_const _)] at hbound
    simp only [integral_const, smul_eq_mul] at hbound ⊢
    have hm := mul_le_mul_of_nonneg_right hbm (sub_nonneg.mpr ht.1)
    linarith
  have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
  have hbm' := lt_of_not_ge hbm
  let m := μ univ
  let σ := m⁻¹ • μ
  let f := b / m.toReal
  let q := σ.quantile (1-f)
  have hmpos : 0 < m.toReal := hb'.trans hbm'
  have hm0 : m ≠ 0 := fun h => hmpos.ne' (by simp [h])
  let : IsProbabilityMeasure σ := ⟨ENNReal.inv_mul_cancel hm0 (measure_ne_top μ _)⟩
  have hf0 : 0 < f := div_pos hb' hmpos
  have hf1 : f < 1 := (div_lt_one hmpos).mpr hbm'
  have hp : 1-f ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hσ : ∀ᵐ w ∂σ, w ∈ Icc c a := Measure.ae_smul_measure hs _
  have hq : q ∈ Icc c a := quantile_mem hσ hp
  obtain ⟨hO, hC⟩ := quantile_tail_bounds σ hf0 hf1
  change σ.real (Ioi q) ≤ f at hO
  change f ≤ σ.real (Ici q) at hC
  have hscale (s : Set ℝ) : σ.real s = m.toReal⁻¹ * μ.real s := by
    simp only [σ, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
  rw [hscale] at hO hC
  have hright : μ.real (Ioi q) ≤ b := by
    apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr hmpos)).mp
    simpa only [f, div_eq_mul_inv, mul_comm b] using hO
  have hleft : b ≤ μ.real (Ici q) := by
    apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr hmpos)).mp
    simpa only [f, div_eq_mul_inv, mul_comm b] using hC
  have hmin := (interior_weighted_quantile μ
    (hs.mono fun _ hw => ⟨hc.trans_le hw.1, hw.2⟩) hb' hbm').2
  exact ⟨q, hq, hright, Or.inr hleft, fun t _ => hmin t⟩

/-- A single separated sign split reduces the absolute residual tail to its boundary value
and one reciprocal-weighted minimum. -/
theorem signed_tail_crossing_two_tests
    (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c a : ℝ} (hc : 0 < c) (hca : c ≤ a) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hlo : ∀ᵐ w ∂Q, w ≤ a → 0 ≤ g w) (hhi : ∀ᵐ w ∂Q, a < w → g w ≤ 0) :
    let ρ := (Q.restrict (Iic a)).withDensity (fun w => ENNReal.ofReal (g w / w))
    let b := -(∫ w in Ioi a, w⁻¹ * g w ∂Q)
    ∃ q ∈ Icc c a,
      ρ.real (Ioi q) ≤ b ∧ (q = c ∨ b ≤ ρ.real (Ici q)) ∧
      (∀ t ≥ c, correction Q g q ≤ correction Q g t) ∧
      ∀ ε ≥ 0, (∀ t ≥ c, |correction Q g t| ≤ ε) ↔
        (correction Q g c ≤ ε ∧ -correction Q g q ≤ ε) := by
  let ρ := lowLaw Q g a
  let b := -(∫ w in Ioi a, w⁻¹ * g w ∂Q)
  let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal
    ((reciprocal_integrable Q g hg hc hQ).restrict (s := Iic a)).2
  have hs : ∀ᵐ w ∂ρ, w ∈ Icc c a := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_of_ae hQ (s := Iic a),
      ae_restrict_mem (μ := Q) (s := Iic a) measurableSet_Iic] with _ hw ha
    exact ⟨hw, ha⟩
  have hb : 0 ≤ b := by
    apply neg_nonneg.mpr
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hQ (s := Ioi a), ae_restrict_of_ae hhi (s := Ioi a),
      ae_restrict_mem (μ := Q) (s := Ioi a) measurableSet_Ioi] with w hw hsign ha
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hc.le.trans hw)) (hsign ha)
  obtain ⟨q, hq, hlow, hhigh, hmin⟩ := finite_hinge_crossing ρ hc hca hb hs
  have hmin' : ∀ t ∈ Icc c a, correction Q g q ≤ correction Q g t := by
    intro t ht
    have h := hmin t ht
    rw [split_residual_objective Q g hg hc hca hQ hlo hq,
      split_residual_objective Q g hg hc hca hQ hlo ht]
    change (ρ.stopLoss q + _) + q * b ≤ (ρ.stopLoss t + _) + t * b
    linarith
  have htail := tail_after_cutoff Q g hg hc hca hQ hhi
  have hqmin : ∀ t ≥ c, correction Q g q ≤ correction Q g t := by
    intro t ht
    by_cases hta : t ≤ a
    · exact hmin' t ⟨ht, hta⟩
    · exact (hmin' a (right_mem_Icc.mpr hca)).trans (htail t (le_of_not_ge hta)).1
  refine ⟨q, hq, hlow, hhigh, hqmin, fun ε he => ⟨fun hall => ?_, ?_⟩⟩
  · exact ⟨(le_abs_self _).trans (hall c le_rfl), (neg_le_abs _).trans (hall q hq.1)⟩
  · rintro ⟨hcBound, hqBound⟩ t ht
    apply abs_le.mpr
    refine ⟨(neg_le.mp hqBound).trans (hqmin t ht), ?_⟩
    by_cases hta : t ≤ a
    · exact ((tail_convex Q g hg hc hQ hlo).le_max_of_mem_Icc
        (left_mem_Icc.mpr hca) (right_mem_Icc.mpr hca) ⟨ht, hta⟩).trans
        (max_le hcBound ((htail a le_rfl).2.trans he))
    · exact (htail t (le_of_not_ge hta)).2.trans he

end CostTransport.SignedResidualTailCheck
