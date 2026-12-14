/- GID: D5/S3/Analytic/Asymptotics/PositiveLogMellin
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PositiveLogMellin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mellin transform of the positive-ray logarithmic profile. -/

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace D5.S3.Analytic.Asymptotics.PositiveLogMellin

noncomputable section

private def unitProfile (u : ℝ) : ℂ := (Real.log (1 + 1 / u) : ℝ)


private theorem unitProfile_eq_sub_log {u : ℝ} (hu : 0 < u) :
    unitProfile u = (Real.log (u + 1) - Real.log u : ℝ) := by
  unfold unitProfile
  rw [← Real.log_div (by positivity : u + 1 ≠ 0) hu.ne']
  congr 2
  field_simp

private theorem unitProfile_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt unitProfile (-1 / ((u : ℂ) * (1 + u))) u := by
  have h := (((hasDerivAt_id u).add_const 1).log (show id u + 1 ≠ 0 from (show 0 < u + 1 by positivity).ne')).sub
    (Real.hasDerivAt_log hu.ne')
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h
  have he : (fun x : ℝ => (Real.log (x + 1) - Real.log x : ℝ) : ℝ → ℂ)
      =ᶠ[𝓝 u] unitProfile := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact (unitProfile_eq_sub_log hx).symm
  convert hc.congr_of_eventuallyEq he.symm using 1
  push_cast [Complex.ofRealCLM_apply, id_eq]
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have h1u : (1 : ℂ) + u ≠ 0 := by exact_mod_cast (show (1 : ℝ) + u ≠ 0 by positivity)
  field_simp [hu', h1u, show (u : ℂ) + 1 ≠ 0 by rwa [add_comm]]
  ring

private theorem unitProfile_top :
    unitProfile =O[atTop] (fun u : ℝ => u ^ (-(1 : ℝ))) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [unitProfile, Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg_one, one_mul]
  rw [abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))), abs_of_pos (inv_pos.mpr hu)]
  simpa [one_div] using Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / u by positivity)

private theorem unitProfile_zero {b : ℝ} (hb : 0 < b) :
    unitProfile =O[𝓝[>] 0] (fun u : ℝ => u ^ (-b)) := by
  have hlog : ContinuousAt (fun u : ℝ => Real.log (u + 1)) 0 :=
    (show ContinuousAt (fun u : ℝ => u + 1) 0 by fun_prop).log
      (by norm_num : (0 : ℝ) + 1 ≠ 0)
  have hone : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] (fun u : ℝ => u ^ (-b)) := by
    apply IsBigO.of_bound 1
    filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hb)).eventually_ge_atTop 1]
      with u hu
    rw [norm_one, one_mul, Real.norm_of_nonneg ((show (1 : ℝ) ≤ u ^ (-b) from hu).trans' zero_le_one)]
    exact hu
  have hlogBigO : (fun u : ℝ => Real.log (u + 1)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) :=
    hlog.continuousWithinAt.tendsto.isBigO_one ℝ
  have h := (hlogBigO.trans hone).sub (isLittleO_log_rpow_nhdsGT_zero (neg_neg_of_pos hb)).isBigO
  have h' : (fun u : ℝ => Real.log (u + 1) - Real.log u) =O[𝓝[>] 0]
      (fun u : ℝ => u ^ (-b)) := h
  have hc : (fun u : ℝ => ((Real.log (u + 1) - Real.log u : ℝ) : ℂ)) =O[𝓝[>] 0]
      (fun u : ℝ => u ^ (-b)) := by
    apply IsBigO.of_norm_left
    simpa only [Complex.norm_real] using h'.norm_left
  exact hc.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu; exact
    (unitProfile_eq_sub_log (show 0 < u from hu)).symm) EventuallyEq.rfl

private theorem unitProfile_convergent {s : ℂ} (hzero : 0 < s.re) (hone : s.re < 1) :
    MellinConvergent unitProfile s := by
  have hc : ContinuousOn unitProfile (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun _ hu => (unitProfile_deriv hu).continuousAt
  exact mellinConvergent_of_isBigO_rpow (hc.locallyIntegrableOn measurableSet_Ioi)
    unitProfile_top hone (unitProfile_zero (b := s.re / 2) (by linarith)) (by linarith)

private theorem unitProfile_boundary {s : ℂ} (hzero : 0 < s.re) (hone : s.re < 1) :
    Tendsto (fun u : ℝ => (u : ℂ) ^ s * unitProfile u) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u : ℝ => (u : ℂ) ^ s * unitProfile u) atTop (𝓝 0) := by
  have hpos : ∀ {u : ℝ}, 0 < u → 0 ≤ Real.log (1 + 1 / u) :=
    fun hu => Real.log_nonneg (le_add_of_nonneg_right (one_div_nonneg.mpr hu.le))
  constructor
  · have hpow : Tendsto (fun u : ℝ => u ^ s.re) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hzero.ne'] using
        (Real.continuousAt_rpow_const 0 s.re (Or.inr hzero.le)).continuousWithinAt.tendsto
    have hlog : Tendsto (fun u : ℝ => Real.log (u + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ => Real.log (u + 1)) 0 :=
        (show ContinuousAt (fun u : ℝ => u + 1) 0 by fun_prop).log
          (by norm_num : (0 : ℝ) + 1 ≠ 0)
      simpa using hc.continuousWithinAt.tendsto
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (hpow.mul hlog).sub (tendsto_log_mul_rpow_nhdsGT_zero hzero)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    change 0 < u at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, unitProfile, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hpos hu)]
    have he := congrArg Complex.re (unitProfile_eq_sub_log hu)
    simpa [unitProfile, mul_sub, mul_comm (Real.log u)] using congrArg (fun x => u ^ s.re * x) he.symm
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun u : ℝ => u ^ (s.re - 1)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, unitProfile, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hpos hu),
        show s.re - 1 = s.re + (-1) by ring, Real.rpow_add hu, Real.rpow_neg_one]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
      simpa [one_div] using Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / u by positivity)
    · simpa using tendsto_rpow_neg_atTop (sub_pos.mpr hone)

private theorem reciprocal_beta {s : ℂ} (hzero : 0 < s.re) (hone : s.re < 1) :
    HasMellin (fun u : ℝ => 1 / (1 + (u : ℂ))) s (Complex.betaIntegral s (1 - s)) := by
  let f (v : ℝ) := v / (1 - v)
  let g (u : ℝ) := (u : ℂ) ^ (s - 1) / (1 + (u : ℂ))
  have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (1 / (1 - v) ^ 2) v := by
    have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using
        (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
    have hder := (hasDerivAt_id v).div hden hn
    convert hder using 1
    · funext x
      rfl
    · change 1 / (1 - v) ^ 2 = (1 * (1 - v) - v * (-1)) / (1 - v) ^ 2
      congr 1
      ring
  have hi : InjOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hy' : 0 < 1 - y := sub_pos.mpr hy.2
    change x / (1 - x) = y / (1 - y) at hxy
    have eq := (div_eq_div_iff hx'.ne' hy'.ne').mp hxy
    linarith
  have him : f '' Ioo 0 1 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact div_pos hv.1 (sub_pos.mpr hv.2)
    · intro hu
      change 0 < u at hu
      have hn : 0 < 1 + u := by positivity
      refine ⟨u / (1 + u), ⟨div_pos hu hn, (div_lt_one hn).mpr (by linarith)⟩, ?_⟩
      dsimp [f]
      field_simp
      ring
  have he : EqOn (fun v => |1 / (1 - v) ^ 2| • g (f v))
      (fun v : ℝ => (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ ((1 - s) - 1)) (Ioo 0 1) := by
    intro v hv
    have hp : 0 < 1 - v := sub_pos.mpr hv.2
    have hn : (1 : ℂ) - v ≠ 0 := by exact_mod_cast hp.ne'
    have hpow : (1 - (v : ℂ)) ^ (s - 1) ≠ 0 :=
      fun h => hn ((Complex.cpow_eq_zero_iff _ _).mp h).1
    have hsum : 1 + (v : ℂ) / (1 - v) = 1 / (1 - v) := by field_simp [hn]; ring
    have hexp : (1 - (v : ℂ)) ^ s =
        (1 - (v : ℂ)) ^ (s - 1) * (1 - (v : ℂ)) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring, Complex.cpow_add _ _ hn, Complex.cpow_one]
    simp only [g, f, abs_of_nonneg (show 0 ≤ (1 : ℝ) / (1 - v) ^ 2 by positivity),
      Complex.real_smul]
    have hvpow := Complex.div_cpow_ofReal_nonneg hv.1.le hp.le (s - 1)
    push_cast at hvpow
    push_cast
    rw [hvpow]
    rw [hsum, show 1 - s - 1 = -s by ring, Complex.cpow_neg, hexp]
    field_simp [hn, hpow]
  have hderiv (v) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt f (1 / (1 - v) ^ 2) (Ioo 0 1) v := (hd v hv).hasDerivWithinAt
  have hh : 0 < (1 - s).re := by simpa [Complex.sub_re] using sub_pos.mpr hone
  have hInt := (Complex.betaIntegral_convergent hzero hh).1
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hInt
  refine ⟨?_, ?_⟩
  · have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hi g
    rw [him, integrableOn_congr_fun he measurableSet_Ioo] at h
    simpa [MellinConvergent, smul_eq_mul, div_eq_mul_inv, one_mul, g] using h.mpr hInt
  · unfold mellin Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hi g
    rw [him] at h
    simp only [smul_eq_mul, mul_one_div]
    rw [h]
    exact setIntegral_congr_fun measurableSet_Ioo he

private theorem unitProfile_mellin {s : ℂ} (hzero : 0 < s.re) (hone : s.re < 1) :
    mellin unitProfile s = (Real.pi : ℂ) / (s * Complex.sin ((Real.pi : ℂ) * s)) := by
  let p (u : ℝ) : ℂ := (u : ℂ) ^ s
  let p' (u : ℝ) : ℂ := s * (u : ℂ) ^ (s - 1)
  let l' (u : ℝ) : ℂ := -1 / ((u : ℂ) * (1 + (u : ℂ)))
  let g (u : ℝ) : ℂ := 1 / (1 + (u : ℂ))
  have hs : s ≠ 0 := by rintro rfl; simp at hzero
  have hp (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : HasDerivAt p (p' u) u :=
    hasDerivAt_ofReal_cpow_const (ne_of_gt hu) hs
  have hright : EqOn (unitProfile * p')
      (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) • unitProfile u)) (Ioi 0) := by
    intro u _
    simp only [Pi.mul_apply, p', smul_eq_mul]
    ring
  have hleft : EqOn (l' * p) (fun u : ℝ => -((u : ℂ) ^ (s - 1) • g u)) (Ioi 0) := by
    intro u hu
    have hn : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    simp only [Pi.mul_apply, l', p, g, smul_eq_mul, Complex.cpow_sub _ _ hn, Complex.cpow_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hconv : HasMellin g s (Complex.betaIntegral s (1 - s)) := reciprocal_beta hzero hone
  have hintRight : IntegrableOn (unitProfile * p') (Ioi 0) :=
    (integrableOn_congr_fun hright measurableSet_Ioi).mpr
      ((unitProfile_convergent hzero hone).const_mul s)
  have hintLeft : IntegrableOn (l' * p) (Ioi 0) :=
    (integrableOn_congr_fun hleft measurableSet_Ioi).mpr hconv.1.neg
  obtain ⟨hbot, htop⟩ := unitProfile_boundary hzero hone
  have hb := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := unitProfile) (v := p) (u' := l') (v' := p')
    (fun u hu => unitProfile_deriv hu) hp hintRight hintLeft
    (by simpa only [Pi.mul_def, p, mul_comm] using hbot)
    (by simpa only [Pi.mul_def, p, mul_comm] using htop)
  change (∫ u in Ioi 0, (unitProfile * p') u) =
    0 - 0 - ∫ u in Ioi 0, (l' * p) u at hb
  rw [setIntegral_congr_fun measurableSet_Ioi hright,
    setIntegral_congr_fun measurableSet_Ioi hleft, integral_const_mul, integral_neg,
    sub_self, zero_sub, neg_neg] at hb
  change s * mellin unitProfile s = mellin g s at hb
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s) (t := 1 - s) hzero
    (by simpa [Complex.sub_re] using sub_pos.mpr hone)
  rw [show s + (1 - s) = 1 by ring, Complex.Gamma_one, one_mul,
    Complex.Gamma_mul_Gamma_one_sub] at hgamma
  rw [hconv.2, ← hgamma] at hb
  calc
    mellin unitProfile s = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) / s :=
      (eq_div_iff hs).mpr (by simpa only [mul_comm s] using hb)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The positive-ray logarithmic profile is absolutely Mellin integrable on the open strip
and its Mellin transform is given by the sine formula. -/
theorem hasMellin_log_one_add_div {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hzero : 0 < s.re) (hone : s.re < 1) :
    HasMellin (fun u : ℝ => (Real.log (1 + a / u) : ℂ)) s
      ((Real.pi : ℂ) * (a : ℂ) ^ s / (s * Complex.sin ((Real.pi : ℂ) * s))) := by
  have hscale : (fun u : ℝ => (Real.log (1 + a / u) : ℂ)) =
      fun u : ℝ => unitProfile (a⁻¹ * u) := by
    funext u
    simp only [unitProfile, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_one, mul_comm]
  rw [hscale]
  refine ⟨MellinConvergent.comp_mul_left (inv_pos.mpr ha) |>.mpr
    (unitProfile_convergent hzero hone), ?_⟩
  rw [mellin_comp_mul_left _ _ (inv_pos.mpr ha), unitProfile_mellin hzero hone,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le, Complex.cpow_neg, inv_inv, smul_eq_mul]
  ring

end
end D5.S3.Analytic.Asymptotics.PositiveLogMellin
