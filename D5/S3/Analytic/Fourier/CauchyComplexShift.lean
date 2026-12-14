/- GID: D5/S3/Analytic/Fourier/CauchyComplexShift
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyComplexShift
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Principal-log formula and removable coincidence for the complex-shifted scalar Cauchy integral, with almost-everywhere one-sided limits and signed jump. -/

import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The complex shifted Cauchy integral -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyComplexShift

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The scalar kernel with inward displacement `δ` and outer separation `d`. -/
def shiftedCauchy (d u x : ℝ) (δ : ℂ) : ℂ :=
  ∫ w : ℝ in Ioi 0, (((w : ℂ) + ((u : ℂ) + δ)) * ((w : ℂ) + ((d + x : ℝ) - δ)))⁻¹

private theorem real_add_mem_slit {a : ℂ} (ha : a ∈ slitPlane) {w : ℝ} (hw : 0 ≤ w) :
    (w : ℂ) + a ∈ slitPlane := by
  rcases mem_slitPlane_iff.mp ha with hre | him
  · exact mem_slitPlane_iff.mpr (Or.inl (by simpa using add_pos_of_nonneg_of_pos hw hre))
  · exact mem_slitPlane_iff.mpr (Or.inr (by simpa using him))

private theorem integrable_reciprocal_product {a b : ℂ} (ha : a ∈ slitPlane)
    (hb : b ∈ slitPlane) :
    IntegrableOn (fun w : ℝ => (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹) (Ioi 0) := by
  let R : ℝ := 1 + 2 * (|a.re| + |b.re|)
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : ContinuousOn (fun w : ℝ => (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹)
      (Ici 0) := by
    refine ((continuous_ofReal.add continuous_const).mul
      (continuous_ofReal.add continuous_const)).continuousOn.inv₀ (fun w hw => ?_)
    exact mul_ne_zero (slitPlane_ne_zero (real_add_mem_slit ha hw))
      (slitPlane_ne_zero (real_add_mem_slit hb hw))
  have hcompact : IntegrableOn (fun w : ℝ => (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹)
      (Icc 0 R) := (hc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have htail : IntegrableOn (fun w : ℝ => (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹)
      (Ioi R) := by
    have hmajorant : IntegrableOn (fun w : ℝ => 4 * (w ^ 2)⁻¹) (Ioi R) := by
      apply integrableOn_Ioi_deriv_of_nonneg'
        (g := fun w : ℝ => -(4 * w⁻¹)) (l := 0)
      · intro w hw
        have hw0 := hR.trans_le (show R ≤ w from hw)
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id w).inv hw0.ne').const_mul 4).fun_neg
      · intro w _
        positivity
      · simpa using (tendsto_inv_atTop_zero.const_mul (4 : ℝ)).neg
    refine hmajorant.mono'
      (hc.aestronglyMeasurable measurableSet_Ici |>.mono_measure
        (Measure.restrict_mono (fun w hw => le_of_lt (hR.trans hw)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hwR : R < w := hw
    have hw0 := hR.trans hwR
    have ha' : w / 2 ≤ ‖(w : ℂ) + a‖ := by
      have h := re_le_norm ((w : ℂ) + a)
      simp only [add_re, ofReal_re] at h
      dsimp [R] at hwR
      linarith [neg_abs_le a.re, abs_nonneg b.re]
    have hb' : w / 2 ≤ ‖(w : ℂ) + b‖ := by
      have h := re_le_norm ((w : ℂ) + b)
      simp only [add_re, ofReal_re] at h
      dsimp [R] at hwR
      linarith [neg_abs_le b.re, abs_nonneg a.re]
    rw [norm_inv, norm_mul]
    calc
      (‖(w : ℂ) + a‖ * ‖(w : ℂ) + b‖)⁻¹ ≤ (w / 2 * (w / 2))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul ha' hb' (by positivity) (norm_nonneg _))
      _ = 4 * (w ^ 2)⁻¹ := by field_simp; ring
  refine (hcompact.union htail).mono_set ?_
  intro w hw
  exact (le_or_gt w R).imp (fun h => ⟨le_of_lt hw, h⟩) id

private theorem tendsto_log_sub_log (a b : ℂ) :
    Tendsto (fun w : ℝ => log ((w : ℂ) + a) - log ((w : ℂ) + b)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun w : ℝ => ((w⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
  have hlog (c : ℂ) : Tendsto (fun w : ℝ => log (1 + c * ((w⁻¹ : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun w : ℝ => 1 + c * ((w⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa using (hinv.const_mul c).const_add 1
    simpa [Function.comp_def] using
      (continuousAt_clog (show (1 : ℂ) ∈ slitPlane by simp [mem_slitPlane_iff])).tendsto.comp h
  have hsplit (c : ℂ) {w : ℝ} (hw : 0 < w) (hc : (w : ℂ) + c ≠ 0) :
      log ((w : ℂ) + c) = Real.log w + log (1 + c * ((w⁻¹ : ℝ) : ℂ)) := by
    have heq : (1 + c * ((w⁻¹ : ℝ) : ℂ)) * (w : ℂ) = (w : ℂ) + c := by
      push_cast
      field_simp [ofReal_ne_zero.mpr hw.ne']
    have hn : 1 + c * ((w⁻¹ : ℝ) : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at heq
      exact hc heq.symm
    rw [← heq, log_mul_ofReal w hw _ hn]
  have hlim := (hlog a).sub (hlog b)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ioi_mem_atTop (1 + max |a.re| |b.re|)] with w hw
  have hw' : 1 + max |a.re| |b.re| < w := hw
  have hw0 : 0 < w := by linarith [le_max_left |a.re| |b.re|, abs_nonneg a.re]
  have hn (c : ℂ) (hc : |c.re| ≤ max |a.re| |b.re|) : (w : ℂ) + c ≠ 0 := by
    apply slitPlane_ne_zero
    apply mem_slitPlane_iff.mpr
    left
    simp only [add_re, ofReal_re]
    linarith [neg_abs_le c.re]
  rw [hsplit a hw0 (hn a (le_max_left ..)), hsplit b hw0 (hn b (le_max_right ..))]
  ring

private theorem integral_reciprocal_product_ne {a b : ℂ} (ha : a ∈ slitPlane)
    (hb : b ∈ slitPlane) (hne : a ≠ b) :
    (∫ w : ℝ in Ioi 0, (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹) =
      (log b - log a) / (b - a) := by
  let F (z : ℂ) := (log (z + a) - log (z + b)) / (b - a)
  have hderiv (w : ℝ) (hw : w ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ => F s) (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹ w := by
    have hwa := real_add_mem_slit ha hw
    have hwb := real_add_mem_slit hb hw
    have da := (hasDerivAt_log hwa).comp (w : ℂ) ((hasDerivAt_id (w : ℂ)).add_const a)
    have db := (hasDerivAt_log hwb).comp (w : ℂ) ((hasDerivAt_id (w : ℂ)).add_const b)
    have heq : (((w : ℂ) + a)⁻¹ * 1 - ((w : ℂ) + b)⁻¹ * 1) / (b - a) =
        (((w : ℂ) + a) * ((w : ℂ) + b))⁻¹ := by
      field_simp [slitPlane_ne_zero hwa, slitPlane_ne_zero hwb, sub_ne_zero.mpr hne.symm]
      ring
    rw [← heq]
    exact ((da.sub db).div_const (b - a)).comp_ofReal
  have hlim : Tendsto (fun w : ℝ => F w) atTop (𝓝 0) := by
    simpa [F] using (tendsto_log_sub_log a b).div_const (b - a)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrable_reciprocal_product ha hb) hlim]
  simp [F, ← neg_div, neg_sub]

private theorem integral_reciprocal_square {a : ℂ} (ha : a ∈ slitPlane) :
    (∫ w : ℝ in Ioi 0, (((w : ℂ) + a) * ((w : ℂ) + a))⁻¹) = a⁻¹ := by
  have hderiv (w : ℝ) (hw : w ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ => -((s : ℂ) + a)⁻¹)
        (((w : ℂ) + a) * ((w : ℂ) + a))⁻¹ w := by
    have h := (((hasDerivAt_id (w : ℂ)).add_const a).inv
      (slitPlane_ne_zero (real_add_mem_slit ha hw))).neg
    simpa [pow_two, div_eq_mul_inv] using h.comp_ofReal
  have hinv : Tendsto (fun w : ℝ => ((w⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
  have hden : Tendsto (fun w : ℝ => 1 + a * ((w⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (hinv.const_mul a).const_add 1
  have hlim : Tendsto (fun s : ℝ => -((s : ℂ) + a)⁻¹) atTop (𝓝 0) := by
    have h := (hinv.div hden one_ne_zero).neg
    simp only [zero_div, neg_zero] at h
    apply h.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with w hw
    have hw0 : 0 < w := hw
    have heq : (1 + a * ((w⁻¹ : ℝ) : ℂ)) * (w : ℂ) = (w : ℂ) + a := by
      push_cast
      field_simp [ofReal_ne_zero.mpr hw0.ne']
    change -(((w⁻¹ : ℝ) : ℂ) / (1 + a * ((w⁻¹ : ℝ) : ℂ))) = -((w : ℂ) + a)⁻¹
    rw [← heq, mul_inv_rev, div_eq_mul_inv, ofReal_inv]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrable_reciprocal_product ha ha) hlim]
  simp

/-- Absolute integrability of the shifted kernel whenever both offsets lie in the principal slit. -/
theorem shiftedCauchy_integrable {d u x : ℝ} {δ : ℂ}
    (ha : (u : ℂ) + δ ∈ slitPlane) (hb : ((d + x : ℝ) : ℂ) - δ ∈ slitPlane) :
    IntegrableOn (fun w : ℝ =>
      (((w : ℂ) + ((u : ℂ) + δ)) * ((w : ℂ) + (((d + x : ℝ) : ℂ) - δ)))⁻¹) (Ioi 0) :=
  integrable_reciprocal_product ha hb

/-- The logarithmic divided difference, with the reciprocal value at coincidence. -/
theorem shiftedCauchy_eq_log {d u x : ℝ} {δ : ℂ}
    (ha : (u : ℂ) + δ ∈ slitPlane) (hb : ((d + x : ℝ) : ℂ) - δ ∈ slitPlane) :
    shiftedCauchy d u x δ =
      if (u : ℂ) + δ = ((d + x : ℝ) : ℂ) - δ then ((u : ℂ) + δ)⁻¹ else
        (log (((d + x : ℝ) : ℂ) - δ) - log ((u : ℂ) + δ)) /
          ((((d + x : ℝ) : ℂ) - δ) - ((u : ℂ) + δ)) := by
  by_cases heq : (u : ℂ) + δ = ((d + x : ℝ) : ℂ) - δ
  · rw [ite_eq_left heq, shiftedCauchy, ← heq]
    exact integral_reciprocal_square ha
  · rw [ite_eq_right heq]
    exact integral_reciprocal_product_ne ha hb heq

/-- The coincidence in the logarithmic formula is removable as the complex shift varies. -/
theorem shiftedCauchy_continuousAt {d u x : ℝ} {δ : ℂ}
    (ha : (u : ℂ) + δ ∈ slitPlane) (hb : ((d + x : ℝ) : ℂ) - δ ∈ slitPlane) :
    ContinuousAt (shiftedCauchy d u x) δ := by
  let a : ℂ → ℂ := fun z => (u : ℂ) + z
  let b : ℂ → ℂ := fun z => ((d + x : ℝ) : ℂ) - z
  have ca : Continuous a := continuous_const.add continuous_id
  have cb : Continuous b := continuous_const.sub continuous_id
  have ea : ∀ᶠ z in 𝓝 δ, a z ∈ slitPlane :=
    ca.continuousAt (isOpen_slitPlane.mem_nhds ha)
  have eb : ∀ᶠ z in 𝓝 δ, b z ∈ slitPlane :=
    cb.continuousAt (isOpen_slitPlane.mem_nhds hb)
  have hgap (z : ℂ) : b z - a z = (b δ - a δ) - 2 * (z - δ) := by
    dsimp [a, b]
    ring
  by_cases heq : a δ = b δ
  · have hderiv :
        HasDerivAt (fun z : ℂ => log (b z) - log (a z)) (-2 * (a δ)⁻¹) δ := by
      have da := (hasDerivAt_id δ).const_add (u : ℂ)
      have db := (hasDerivAt_id δ).const_sub ((d + x : ℝ) : ℂ)
      have h := ((hasDerivAt_log hb).comp δ db).sub ((hasDerivAt_log ha).comp δ da)
      have he : (b δ)⁻¹ * (-1) - (a δ)⁻¹ * 1 = -2 * (a δ)⁻¹ := by
        rw [← heq]
        ring
      rw [← he]
      exact h
    rw [continuousAt_iff_punctured_nhds, shiftedCauchy_eq_log ha hb, ite_eq_left heq]
    have hlim := hderiv.tendsto_slope.div_const (-2)
    rw [mul_div_cancel_left₀ _ (by norm_num : (-2 : ℂ) ≠ 0)] at hlim
    apply hlim.congr'
    filter_upwards [ea.filter_mono nhdsWithin_le_nhds, eb.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := δ) (s := ({δ}ᶜ : Set ℂ))] with z hza hzb hz
    have hzδ : z ≠ δ := by simpa using hz
    have hgap' : b z - a z = (-2) * (z - δ) := by rw [hgap, heq, sub_self, zero_sub, neg_mul]
    have hne : a z ≠ b z := by
      apply Ne.symm
      rw [← sub_ne_zero, hgap']
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hzδ)
    rw [shiftedCauchy_eq_log hza hzb, ite_eq_right hne]
    rw [slope_def_field, show log (b δ) - log (a δ) = 0 by rw [heq, sub_self], sub_zero]
    change (log (b z) - log (a z)) / (z - δ) / (-2) = (log (b z) - log (a z)) / (b z - a z)
    rw [hgap', div_div, mul_comm (z - δ)]
  · have hne : ∀ᶠ z in 𝓝 δ, a z ≠ b z :=
      (ca.continuousAt.ne_iff_eventually_ne cb.continuousAt).mp heq
    have hratio : ContinuousAt (fun z => (log (b z) - log (a z)) / (b z - a z)) δ :=
      (((continuousAt_clog hb).comp cb.continuousAt).sub
        ((continuousAt_clog ha).comp ca.continuousAt)).div
          (cb.continuousAt.sub ca.continuousAt) (sub_ne_zero.mpr (Ne.symm heq))
    change Tendsto _ _ _
    rw [shiftedCauchy_eq_log ha hb, ite_eq_right heq]
    apply hratio.tendsto.congr'
    filter_upwards [ea, eb, hne] with z hza hzb hz
    rw [shiftedCauchy_eq_log hza hzb, ite_eq_right hz]

/-- On the real axis the literal integral agrees with the already defined real kernel. -/
theorem shiftedCauchy_ofReal (N δ u x : ℝ) :
    shiftedCauchy (2 * N) u x δ =
      (CauchyCompoundMoment.continuedCauchy N (N - δ) u x : ℂ) := by
  unfold shiftedCauchy CauchyCompoundMoment.continuedCauchy
  rw [← integral_complex_ofReal]
  congr 1
  funext w
  push_cast
  congr 1
  ring

/-- Scalar values on the two banks, with zero assigned at the exceptional point `u = t`. -/
def shiftedCauchyBank (upper : Bool) (N t u x : ℝ) : ℂ :=
  if u < t then
    ((Real.log (2 * N + x + t) : ℂ) -
      ((Real.log (t - u) : ℂ) + (if upper then 1 else -1) * (Real.pi : ℂ) * I)) /
        (2 * (N : ℂ) + x - u + 2 * (t : ℂ))
  else if t < u then (CauchyCompoundMoment.continuedCauchy N (N + t) u x : ℂ)
  else 0

private theorem tendsto_shiftedCauchyBank {N t u x : ℝ} (hbpos : 0 < 2 * N + x + t)
    (hu : u ≠ t) (upper : Bool) :
    Tendsto (shiftedCauchy (2 * N) u x)
      (𝓝[{z : ℂ | (if upper then 0 < z.im else z.im < 0)}] (-(t : ℂ)))
      (𝓝 (shiftedCauchyBank upper N t u x)) := by
  let a : ℂ → ℂ := fun z => (u : ℂ) + z
  let b : ℂ → ℂ := fun z => ((2 * N + x : ℝ) : ℂ) - z
  let z₀ : ℂ := -(t : ℂ)
  let s : Set ℂ := {z | if upper then 0 < z.im else z.im < 0}
  let l := 𝓝[s] z₀
  have ca : Continuous a := continuous_const.add continuous_id
  have cb : Continuous b := continuous_const.sub continuous_id
  have ha₀ : a z₀ = ((u - t : ℝ) : ℂ) := by simp [a, z₀, sub_eq_add_neg]
  have hb₀ : b z₀ = ((2 * N + x + t : ℝ) : ℂ) := by push_cast; simp [b, z₀, sub_eq_add_neg]
  have hbslit : b z₀ ∈ slitPlane := by rw [hb₀, ofReal_mem_slitPlane]; exact hbpos
  by_cases hut : u < t
  · have hagap : (a z₀).re < 0 := by rw [ha₀, ofReal_re]; linarith
    have hazero : (a z₀).im = 0 := by rw [ha₀, ofReal_im]
    have haNorm : ‖a z₀‖ = t - u := by
      rw [ha₀, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hut), neg_sub]
    have htA : Tendsto (fun z => log (a z)) l
        (𝓝 ((Real.log (t - u) : ℂ) + (if upper then 1 else -1) * (Real.pi : ℂ) * I)) := by
      cases upper
      · have ha' : Tendsto a l (𝓝[{z : ℂ | z.im < 0}] (a z₀)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨ca.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin (a := z₀) (s := s)] with z hz
          simpa [a] using (show z.im < 0 from hz)
        simpa [Function.comp_def, haNorm, sub_eq_add_neg] using
          (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hagap hazero).comp ha'
      · have ha' : Tendsto a l (𝓝[{z : ℂ | 0 ≤ z.im}] (a z₀)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨ca.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin (a := z₀) (s := s)] with z hz
          simpa [a] using (show 0 < z.im from hz).le
        simpa [Function.comp_def, haNorm] using
          (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hagap hazero).comp ha'
    have htB : Tendsto (fun z => log (b z)) l (𝓝 ((Real.log (2 * N + x + t) : ℝ) : ℂ)) := by
      have h := ((continuousAt_clog hbslit).comp cb.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := s) (a := z₀))
      simpa [Function.comp_def, hb₀, ofReal_log hbpos.le] using h
    have htGap : Tendsto (fun z => b z - a z) l (𝓝 (b z₀ - a z₀)) :=
      (cb.sub ca).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hGap : b z₀ - a z₀ = 2 * (N : ℂ) + x - u + 2 * (t : ℂ) := by
      rw [ha₀, hb₀]
      push_cast
      ring
    have hne : b z₀ - a z₀ ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      rw [ha₀, hb₀] at h
      simp only [sub_re, ofReal_re, zero_re] at h
      linarith
    change Tendsto (shiftedCauchy (2 * N) u x) l (𝓝 (shiftedCauchyBank upper N t u x))
    rw [shiftedCauchyBank, ite_eq_left hut, ← hGap]
    apply ((htB.sub htA).div htGap hne).congr'
    have he : ∀ᶠ z in l, b z - a z ≠ 0 := htGap.eventually_ne hne
    filter_upwards [he, self_mem_nhdsWithin (a := z₀) (s := s)] with z hzGap hz
    have hzim : z.im ≠ 0 := by
      cases upper
      · exact (show z.im < 0 from hz).ne
      · exact (show 0 < z.im from hz).ne'
    have ha : a z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa [a] using hzim))
    have hb : b z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa [b] using hzim))
    rw [shiftedCauchy_eq_log ha hb, ite_eq_right (Ne.symm (sub_ne_zero.mp hzGap))]
    rfl
  · have htu := lt_of_le_of_ne (le_of_not_gt hut) (Ne.symm hu)
    have haslit : a z₀ ∈ slitPlane := by
      rw [ha₀, ofReal_mem_slitPlane]
      exact sub_pos.mpr htu
    change Tendsto (shiftedCauchy (2 * N) u x) l (𝓝 (shiftedCauchyBank upper N t u x))
    rw [shiftedCauchyBank, ite_eq_right hut, ite_eq_left htu]
    have hreal : shiftedCauchy (2 * N) u x z₀ =
        (CauchyCompoundMoment.continuedCauchy N (N + t) u x : ℂ) := by
      simpa [z₀, sub_neg_eq_add] using shiftedCauchy_ofReal N (-t) u x
    rw [← hreal]
    exact (shiftedCauchy_continuousAt haslit hbslit).tendsto.mono_left nhdsWithin_le_nhds

/-- Almost everywhere on the open window, both one-sided limits exist and their
upper-minus-lower difference is the signed Cauchy jump. -/
theorem shiftedCauchy_banks_ae {N m t x : ℝ} (hbpos : 0 < 2 * N + x + t) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) m),
      Tendsto (shiftedCauchy (2 * N) u x) (𝓝[{z : ℂ | 0 < z.im}] (-(t : ℂ)))
          (𝓝 (shiftedCauchyBank true N t u x)) ∧
        Tendsto (shiftedCauchy (2 * N) u x) (𝓝[{z : ℂ | z.im < 0}] (-(t : ℂ)))
          (𝓝 (shiftedCauchyBank false N t u x)) ∧
        shiftedCauchyBank true N t u x - shiftedCauchyBank false N t u x =
          (Ioo (0 : ℝ) t).indicator
            (fun u => -(2 * (Real.pi : ℂ) * I) /
              (2 * (N : ℂ) + x - u + 2 * (t : ℂ))) u := by
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioo] with u hu hum
  refine ⟨tendsto_shiftedCauchyBank hbpos hu true, tendsto_shiftedCauchyBank hbpos hu false, ?_⟩
  by_cases hut : u < t
  · rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) t from ⟨hum.1, hut⟩)]
    simp only [shiftedCauchyBank, ite_eq_left hut, ite_true, Bool.false_eq_true, ite_false]
    rw [← sub_div]
    congr 1
    ring
  · rw [indicator_of_notMem (fun h : u ∈ Ioo (0 : ℝ) t => hut h.2)]
    simp only [shiftedCauchyBank, ite_eq_right hut, sub_self]


end

end D5.S3.Analytic.Fourier.CauchyComplexShift
