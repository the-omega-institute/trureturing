/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Logarithmic density from the centered Archimedean term. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.WindowSmoothing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory Set Topology
open scoped FourierTransform
open D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest (archimedeanKernel)

noncomputable section

namespace Hyman40234

def regularPart (κ : ℝ → ℝ) (u : ℝ) : ℝ :=
  κ u * (Real.exp (u / 2) - archimedeanKernel u) + Real.exp (-u) / (2 * u)

def centeredTerm (κ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - archimedeanKernel u) *
    (κ u * (Real.cos (y * u) - 1))

def formulaDensity (κ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure) + centeredTerm κ y / Real.pi

private theorem damped_integrable (y : ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * ((1 - Real.cos (y * u)) / u)) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mul_bdd (c := |y|)
    (((measurable_const.sub (Real.measurable_cos.comp (measurable_const.mul measurable_id))).div
      measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu', div_le_iff₀ hu']
  simpa only [Real.cos_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hu'] using
    (Real.abs_cos_sub_cos_le 0 (y * u))

private theorem exp_sin_integral (y : ℝ) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (y * u)) = y / (1 + y ^ 2) := by
  let a : ℂ := -1 + Complex.I * (y : ℂ)
  have ha : a.re < 0 := by simp [a]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  calc
    _ = ∫ u : ℝ in Ioi (0 : ℝ), (Complex.exp (a * (u : ℂ))).im := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      simp [a, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    _ = ((∫ u : ℝ in Ioi (0 : ℝ), Complex.exp (a * (u : ℂ))) : ℂ).im :=
      integral_im hi
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi ha]
      norm_num [a, Complex.div_im, Complex.normSq_apply]
      ring

theorem exp_cos_log (y : ℝ) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-u) * ((1 - Real.cos (y * u)) / u)) =
      Real.log (1 + y ^ 2) / 2 := by
  let F : ℝ → ℝ → ℝ := fun y u => Real.exp (-u) * ((1 - Real.cos (y * u)) / u)
  let G : ℝ → ℝ → ℝ := fun y u => Real.exp (-u) * Real.sin (y * u)
  have hd (z : ℝ) : HasDerivAt (fun x => ∫ u in Ioi (0 : ℝ), F x u)
      (z / (1 + z ^ 2)) z := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := G)
      (bound := fun u => Real.exp (-u)) (s := univ)
      (univ_mem : (univ : Set ℝ) ∈ 𝓝 z)
      (Eventually.of_forall fun x => by dsimp [F]; fun_prop)
      (damped_integrable z) (by dsimp [G]; fun_prop) ?_
      (integrableOn_exp_neg_Ioi 0) ?_
    · exact (exp_sin_integral z) ▸ h.2
    · exact ae_of_all _ fun u x _ => by
        rw [show G x u = Real.exp (-u) * Real.sin (x * u) from rfl,
          norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro x _
      have hu' : u ≠ 0 := (show 0 < u from hu).ne'
      apply (((((hasDerivAt_id x).mul_const u).cos).const_sub 1).div_const u
        |>.const_mul (Real.exp (-u))).congr_deriv
      dsimp [G]
      field_simp
  have hl (z : ℝ) : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2) / 2)
      (z / (1 + z ^ 2)) z := by
    apply (((((hasDerivAt_id z).pow 2).const_add 1).log (by dsimp; positivity)).div_const 2)
      |>.congr_deriv
    dsimp
    ring
  have hsub (z : ℝ) :
      HasDerivAt (fun x => (∫ u in Ioi (0 : ℝ), F x u) -
        Real.log (1 + x ^ 2) / 2) 0 z := by
    simpa only [sub_self] using (hd z).fun_sub (hl z)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := y) (fun z _ => hsub z) (intervalIntegrable_const (c := (0 : ℝ)))
  simpa [F, sub_eq_zero] using h.symm

private theorem damped_half_integrable (y : ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * ((1 - Real.cos (y * u)) / u) / 2) (Ioi 0) :=
  (damped_integrable y).div_const 2

theorem regularPart_integrable {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1) :
    IntegrableOn (regularPart κ) (Ioi 0) := by
  let E : ℝ → ℝ := dslope (fun u : ℝ => Real.exp (2 * u)) 0
  have hE : AnalyticAt ℝ E 0 := by
    have ha : AnalyticAt ℝ (fun u : ℝ => Real.exp (2 * u)) 0 :=
      (analyticAt_rexp (x := 2 * 0)).comp
        (analyticAt_const.mul analyticAt_id)
    obtain ⟨p, hp⟩ := ha
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hE0 : E 0 = 2 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
    simpa [E, dslope_same] using hd.deriv
  let N : ℝ → ℝ := fun u => Real.exp (-u) * E u - 2 * κ u * Real.exp (-u / 2)
  have hN0 : N 0 = 0 := by simp [N, hE0, hκ0]
  let R : ℝ → ℝ := fun u => κ u * Real.exp (u / 2) + dslope N 0 u / (2 * E u)
  have hReq (u : ℝ) (hu : 0 < u) : regularPart κ u = R u := by
    have hden : Real.exp (2 * u) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * u))).ne'
    have hEu : E u = (Real.exp (2 * u) - 1) / u := by
      simp [E, dslope_of_ne _ hu.ne', slope, div_eq_inv_mul]
    dsimp only [R, regularPart, archimedeanKernel]
    rw [dslope_of_ne _ hu.ne', slope, sub_zero, hN0]
    change _ = κ u * Real.exp (u / 2) + u⁻¹ * (N u - 0) / (2 * E u)
    dsimp only [N]
    rw [hEu]
    field_simp
    ring
  have hR0 : ContinuousAt R 0 := by
    have hNd : DifferentiableAt ℝ N 0 := by
      have := hE.differentiableAt
      have := (hκ.differentiable one_ne_zero) 0
      dsimp only [N]
      fun_prop
    have hQ := continuousAt_dslope_same.mpr hNd
    have hD : ContinuousAt (fun u => 2 * E u) 0 := continuousAt_const.mul hE.continuousAt
    have hD0 : 2 * E 0 ≠ 0 := by rw [hE0]; norm_num
    exact (hκ.continuous.continuousAt.mul (by fun_prop)).add (hQ.div hD hD0)
  obtain ⟨B, hB⟩ := hK.isCompact.isBounded.bddAbove
  let b : ℝ := max 1 (B + 1)
  have hb : 1 ≤ b := le_max_left _ _
  have hκtail (u : ℝ) (hu : u ∈ Ioi b) : κ u = 0 := by
    by_contra hn
    have hle := hB (subset_closure (show u ∈ Function.support κ from hn))
    exact (not_lt_of_ge hle) ((lt_add_one B).trans_le (le_max_right _ _) |>.trans hu)
  have hRcont : ContinuousOn R (Icc 0 b) := by
    intro u hu
    rcases hu.1.eq_or_lt with he | hp
    · exact he ▸ hR0.continuousWithinAt
    · have h : ContinuousAt (regularPart κ) u := by
        have hden : Real.exp (2 * u) - 1 ≠ 0 :=
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * u))).ne'
        have hne : u ≠ 0 := hp.ne'
        have := hκ.continuous
        unfold regularPart archimedeanKernel
        fun_prop (disch := positivity)
      refine (h.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hp] with v hv
      exact hReq v hv
  have hnear : IntegrableOn (regularPart κ) (Ioc 0 b) := by
    refine (hRcont.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hReq u hu.1).symm
  have htail : IntegrableOn (regularPart κ) (Ioi b) := by
    refine (integrableOn_exp_neg_Ioi b |>.mul_bdd (c := 1)
      (g := fun u : ℝ => (2 * u)⁻¹)
      ((measurable_const.mul measurable_id).inv.aestronglyMeasurable) ?_).congr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 1 ≤ u := hb.trans hu.le
      have hp : 0 < 2 * u := by linarith
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_le_one₀ hp]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp [regularPart, hκtail u hu, div_eq_mul_inv]
  have hset : Ioc 0 b ∪ Ioi b = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (by linarith)
  rw [← hset]
  exact hnear.union htail

private theorem integrableOn_mul_cos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (y : ℝ) :
    IntegrableOn (fun u => f u * Real.cos (y * u)) (Ioi (0 : ℝ)) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)

theorem centeredTerm_exact {κ : ℝ → ℝ}
    (hh : IntegrableOn (regularPart κ) (Ioi 0)) (y : ℝ) :
    centeredTerm κ y = Real.log (1 + y ^ 2) / 4 -
      (∫ u in Ioi (0 : ℝ), regularPart κ u) +
      ∫ u in Ioi (0 : ℝ), regularPart κ u * Real.cos (y * u) := by
  have hc := integrableOn_mul_cos hh y
  calc
    _ = ∫ u in Ioi (0 : ℝ),
      Real.exp (-u) * ((1 - Real.cos (y * u)) / u) / 2 -
        regularPart κ u + regularPart κ u * Real.cos (y * u) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hne : u ≠ 0 := (show 0 < u from hu).ne'
      unfold regularPart
      field_simp
      ring
    _ = _ := by
      let F : ℝ → ℝ := fun u => Real.exp (-u) * ((1 - Real.cos (y * u)) / u) / 2
      change (∫ u in Ioi (0 : ℝ), (F - regularPart κ) u + regularPart κ u * Real.cos (y * u)) = _
      have hF : IntegrableOn F (Ioi (0 : ℝ)) := damped_half_integrable y
      rw [integral_add (hF.sub hh) hc]
      change (∫ u in Ioi (0 : ℝ), F u - regularPart κ u) + _ = _
      rw [integral_sub hF hh]
      dsimp only [F]
      rw [integral_div, exp_cos_log]
      ring

theorem cosine_halfline_tendsto_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun y => ∫ u in Ioi (0 : ℝ), f u * Real.cos (y * u)) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun u => (f u : ℂ))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hf.ofReal
  have hscale : Tendsto (fun y : ℝ => y / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_div_const_atTop_of_pos (f := fun y : ℝ => y)
      (by positivity : 0 < 2 * Real.pi)).2 tendsto_id).mono_right atTop_le_cocompact
  have h := (Complex.continuous_re.tendsto 0).comp ((Real.zero_at_infty_fourier g).comp hscale)
  have heq (y : ℝ) : (𝓕 g (y / (2 * Real.pi))).re =
      ∫ u in Ioi (0 : ℝ), f u * Real.cos (y * u) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let e : ℝ → ℂ := fun u => Complex.exp (↑(-2 * Real.pi * u * (y / (2 * Real.pi))) * Complex.I)
    have he (u : ℝ) : ‖e u‖ = 1 := by
      change ‖Complex.exp (Complex.ofReal _ * Complex.I)‖ = 1
      rw [Complex.norm_exp, Complex.mul_re]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
        sub_self, Real.exp_zero]
    have hei : Integrable (fun u => g u * e u) :=
      hg.mul_bdd (c := 1) (by dsimp [e]; fun_prop) (ae_of_all _ fun u => (he u).le)
    change (∫ u, e u • g u).re = _
    simp_rw [smul_eq_mul, mul_comm (e _)]
    have hre : (∫ u, (g u * e u).re) = (∫ u, g u * e u).re := integral_re hei
    rw [← hre, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · have harg : -2 * Real.pi * u * (y / (2 * Real.pi)) = -(y * u) := by
          field_simp [Real.pi_ne_zero]
        have hexp : e u = Complex.exp (Complex.ofReal (-(y * u)) * Complex.I) := by
          dsimp only [e]
          rw [harg]
        simp [g, hu, hexp, Complex.mul_re, Complex.mul_im, Complex.exp_re]
      · simp [g, hu]
  have ht : Tendsto (fun y : ℝ => (𝓕 g (y / (2 * Real.pi))).re) atTop (𝓝 0) := by
    change Tendsto (fun y : ℝ => (𝓕 g (y / (2 * Real.pi))).re) atTop (𝓝 (Complex.re 0)) at h
    rw [Complex.zero_re] at h
    exact h
  exact ht.congr heq

private theorem log_quadratic_error :
    Tendsto (fun y : ℝ => Real.log (1 + y ^ 2) / 4 - Real.log y / 2) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => Real.log (1 + y⁻¹ ^ 2) / 4) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)
    simpa using ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (show Tendsto (fun y : ℝ => 1 + y⁻¹ ^ 2) atTop (𝓝 1) by simpa using ht)).div_const 4
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy0 := hy.ne'
  have he : 1 + y ^ 2 = (1 + y⁻¹ ^ 2) * y ^ 2 := by field_simp; ring
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

theorem formulaDensity_log_limit {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1) :
    ∃ c : ℝ, Tendsto (fun y => formulaDensity κ y - Real.log y / (2 * Real.pi) - c)
      atTop (𝓝 0) := by
  have hh := regularPart_integrable hκ hK hκ0
  refine ⟨(∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure) -
    (∫ u in Ioi (0 : ℝ), regularPart κ u) / Real.pi, ?_⟩
  have h := (log_quadratic_error.add (cosine_halfline_tendsto_zero hh)).div_const Real.pi
  simp only [zero_add, zero_div] at h
  refine h.congr (fun y => ?_)
  rw [formulaDensity, centeredTerm_exact hh y]
  ring

end Hyman40234
