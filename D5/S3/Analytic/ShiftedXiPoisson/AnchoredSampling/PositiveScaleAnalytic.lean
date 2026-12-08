/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitContDiff]
   utility: none
   digest: The optimal ratios and attained gap coefficient extend analytically at every admissible positive scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic

open AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex normalize_minimizer
    three_design_uniform_quadratic_gap samplingCost_normalize)
open AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique scale_gap_quotient_minimizer_left)
open AnchoredSamplingOptimizerPaths
  (costPair cost_differentiableAt gapStationaryEquation hasDerivAt_gap_of_off_diagonal
    scaleGap_strictConvex scalar_map_invertible)
open PositiveScaleCurvature (gap_quotient_curvature)
open ZeroScaleAnalytic (costPair_analytic costStationary costStationary_analytic)

private theorem cost_argument_pos {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - t * r :=
  sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht).trans_lt hr.2)

private theorem cost_along_analytic {t : ℝ} {U : ℝ → ℝ} (ht : t ≤ 1)
    (hU : ContDiffAt ℝ ω U t) (hr : U t ∈ Ioo 0 1) :
    ContDiffAt ℝ ω (fun s => normalizedCost s (U s)) t := by
  change ContDiffAt ℝ ω (costPair ∘ fun s => (s, U s)) t
  exact (costPair_analytic (p := (t, U t)) hr (cost_argument_pos ht hr)).comp t
    (contDiffAt_id.prodMk hU)

private theorem gapStationary_analytic {t b : ℝ} {A : ℝ → ℝ}
    (ht : t ≤ 1) (ha : A t ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hAs : ContDiffAt ℝ ω A t) : ContDiffAt ℝ ω (gapStationaryEquation A) (t, b) := by
  have hd := costStationary_analytic (p := (t, b)) hb (cost_argument_pos ht hb)
  have hcost := costPair_analytic (p := (t, b)) hb (cost_argument_pos ht hb)
  have hcostA := (cost_along_analytic ht hAs ha).comp (t, b) contDiffAt_fst
  have hcomp := hAs.comp (t, b) contDiffAt_fst
  change ContDiffAt ℝ ω (fun p : ℝ × ℝ => costStationary p * (p.2 - A p.1) -
    2 * (costPair p - normalizedCost p.1 (A p.1))) (t, b)
  exact (hd.mul (contDiffAt_snd.sub hcomp)).sub
    (contDiffAt_const.mul (hcost.sub hcostA))

private theorem analytic_stationary_branch {equation : ℝ × ℝ → ℝ} {t r d : ℝ}
    (hsmooth : ContDiffAt ℝ ω equation (t, r)) (hz : equation (t, r) = 0)
    (hd : HasDerivAt (fun x => equation (t, x)) d r) (hd0 : d ≠ 0) :
    ∃ branch : ℝ → ℝ, branch t = r ∧ ContDiffAt ℝ ω branch t ∧
      ∀ᶠ s in 𝓝 t, equation (s, branch s) = 0 := by
  let L := fderiv ℝ equation (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hf := (hsmooth.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fun x => equation (t, x)) L r :=
    hf.comp r (hasFDerivAt_prodMk_right t r)
  have hL1 : L 1 = d := by rw [← hL.hasDerivAt.deriv, hd.deriv]
  have hi : L.IsInvertible := scalar_map_invertible (hL1 ▸ hd0)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hsmooth.implicitFunction hn hi, hsmooth.implicitFunction_apply_self hn hi,
    hsmooth.contDiffAt_implicitFunction hn hi, ?_⟩
  simpa only [hz] using hsmooth.eventually_apply_implicitFunction hn hi

private theorem local_minimum_of_stationarity {f : ℝ → ℝ} {x : ℝ}
    (hconv : ConvexOn ℝ (Ioo 0 1) f) (hx : x ∈ Ioo 0 1) (hd : HasDerivAt f 0 x) :
    IsMinOn f (Ioo 0 1) x :=
  hconv.isMinOn_of_rightDeriv_eq_zero (by simpa only [interior_Ioo] using hx)
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))

private theorem cost_optimum_curvature {t a b : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (ham : IsMinOn (normalizedCost t) (Ioo 0 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b)
    (hne : b ≠ a) : 0 < iteratedDeriv 2 (normalizedCost t) a := by
  obtain ⟨z, hz, hopt, hbound⟩ := three_design_uniform_quadratic_gap ht
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2/3).trans hz.1, hz.2⟩
  have he : z = a := (normalizedCost_strictConvex ht).eq_of_isMinOn
    (normalize_minimizer ht hz' ((hopt (z, 1)).2 rfl).2) ham hz' ha
  subst z
  have hgap := hbound b 1 hb.1 hb.2 le_rfl
  simp only [div_one, one_pow, one_mul] at hgap
  rw [samplingCost_normalize ht ha, samplingCost_normalize ht hb] at hgap
  have hp : 0 < 8 - 2 * t := by linarith [ht.2]
  have hob : 64 * (b - a) ^ 2 ≤ normalizedCost t b - normalizedCost t a := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hgap]
  have hk : 64 ≤ quadraticGapQuotient (normalizedCost t) a b := by
    rw [quadraticGapQuotient, ite_eq_right hne]
    exact (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).2 hob
  have h := hk.trans (hbm ha)
  rw [quadraticGapQuotient, ite_eq_left rfl] at h
  linarith only [h]

private theorem gapStationary_radial {t a b : ℝ} {A : ℝ → ℝ}
    (ht : t ∈ Ioc 0 1) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hA : A t = a) (hne : b ≠ a)
    (ha0 : deriv (normalizedCost t) a = 0)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) :
    ∃ d : ℝ, d ≠ 0 ∧ gapStationaryEquation A (t, b) = 0 ∧
      HasDerivAt (fun r => gapStationaryEquation A (t, r)) d b := by
  let Q := quadraticGapQuotient (normalizedCost t) a
  have hQ0 : deriv Q b = 0 := (hbm.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
  obtain ⟨heq, hpositive⟩ := gap_quotient_curvature t a b ht ha hb ha0
  have hc : 0 < deriv (deriv Q) b := by
    change iteratedDeriv 2 Q b = _ at heq
    rw [show iteratedDeriv 2 Q = deriv (deriv Q) by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]] at heq
    rw [heq]
    exact hpositive
  have hQ2 := (differentiableAt_of_deriv_ne_zero hc.ne').hasDerivAt
  have he : (fun r => gapStationaryEquation A (t, r)) =ᶠ[𝓝 b]
      (fun r => deriv Q r * (r - a) ^ 3) := by
    filter_upwards [isOpen_Ioo.mem_nhds hb, isOpen_ne.mem_nhds hne] with r hr hrne
    have hd := hasDerivAt_gap_of_off_diagonal hrne (cost_differentiableAt hr (cost_argument_pos ht.2 hr))
    rw [show deriv Q r = _ from hd.deriv,
      div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr hrne))]
    simp only [gapStationaryEquation, hA]
  refine ⟨deriv (deriv Q) b * (b - a)^3,
    mul_ne_zero hc.ne' (pow_ne_zero 3 (sub_ne_zero.mpr hne)), ?_, ?_⟩
  · simpa only [hQ0, zero_mul] using he.eq_of_nhds
  · have h := (hQ2.fun_mul (((hasDerivAt_id b).sub_const a).pow 3)).congr_of_eventuallyEq he
    simpa only [Pi.pow_apply, id_eq, hQ0, zero_mul, add_zero] using h

private theorem analytic_at_for_selections {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 1)
    (a b : ℝ → ℝ)
    (hoptA : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hoptB : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    ∃ A B K : ℝ → ℝ,
      AnalyticAt ℝ A t₀ ∧ AnalyticAt ℝ B t₀ ∧ AnalyticAt ℝ K t₀ ∧
        A =ᶠ[𝓝[Ioc 0 1] t₀] a ∧ B =ᶠ[𝓝[Ioc 0 1] t₀] b ∧
        K =ᶠ[𝓝[Ioc 0 1] t₀] (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t)) := by
  obtain ⟨ha, ham⟩ := hoptA t₀ ht₀
  obtain ⟨hb, hbm⟩ := hoptB t₀ ht₀
  have hba : b t₀ < a t₀ := by
    obtain ⟨z, hz, hopt, _, _, hlt⟩ := scale_gap_quotient_minimizer_left ht₀
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2/3).trans hz.1, hz.2⟩
    have hzm := normalize_minimizer ht₀ hz' ((hopt (z, 1)).2 rfl).2
    have heq := (normalizedCost_strictConvex ht₀).eq_of_isMinOn ham hzm ha hz'
    rw [heq] at hbm ⊢
    exact hlt (b t₀) hb hbm
  have ha₀ : costStationary (t₀, a t₀) = 0 :=
    (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hca := cost_optimum_curvature ht₀ ha hb ham hbm hba.ne
  have hca' : 0 < deriv (deriv (normalizedCost t₀)) (a t₀) := by
    rw [show iteratedDeriv 2 (normalizedCost t₀) = deriv (deriv (normalizedCost t₀)) by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hca
    exact hca
  obtain ⟨A, hA, hAs, hAz⟩ := analytic_stationary_branch
    (costStationary_analytic (p := (t₀, a t₀)) ha (cost_argument_pos ht₀.2 ha)) ha₀
    (differentiableAt_of_deriv_ne_zero hca'.ne').hasDerivAt hca'.ne'
  have hAm : ∀ᶠ t in 𝓝 t₀, A t ∈ Ioo 0 1 :=
    hAs.continuousAt (isOpen_Ioo.mem_nhds (hA.symm ▸ ha))
  have hAe : A =ᶠ[𝓝[Ioc 0 1] t₀] a := by
    filter_upwards [self_mem_nhdsWithin, hAm.filter_mono nhdsWithin_le_nhds,
      hAz.filter_mono nhdsWithin_le_nhds] with t ht hmem hz
    have hconv := normalizedCost_strictConvex ht
    have hd := (cost_differentiableAt hmem (cost_argument_pos ht.2 hmem)).hasDerivAt
    have hmin := local_minimum_of_stationarity hconv.convexOn hmem (hz ▸ hd)
    exact hconv.eq_of_isMinOn hmin (hoptA t ht).2 hmem (hoptA t ht).1
  obtain ⟨d, hdne, hgap0, hgd⟩ :=
    gapStationary_radial ht₀ ha hb hA hba.ne ha₀ hbm
  obtain ⟨B, hB, hBs, hBz⟩ := analytic_stationary_branch
    (gapStationary_analytic ht₀.2 (hA.symm ▸ ha) hb hAs) hgap0 hgd hdne
  have hBm : ∀ᶠ t in 𝓝 t₀, B t ∈ Ioo 0 1 :=
    hBs.continuousAt (isOpen_Ioo.mem_nhds (hB.symm ▸ hb))
  have hsep : B t₀ < A t₀ := by simpa only [hA, hB] using hba
  have hBA : ∀ᶠ t in 𝓝 t₀, B t < A t :=
    hBs.continuousAt.eventually_lt hAs.continuousAt hsep
  have hBe : B =ᶠ[𝓝[Ioc 0 1] t₀] b := by
    filter_upwards [self_mem_nhdsWithin, hAe, hBm.filter_mono nhdsWithin_le_nhds,
      hBA.filter_mono nhdsWithin_le_nhds, hBz.filter_mono nhdsWithin_le_nhds]
      with t ht hEq hmem hlt hz
    have hconv := scaleGap_strictConvex ht (hoptA t ht).1 (hoptA t ht).2
    have hne : B t ≠ a t := by rw [← hEq]; exact hlt.ne
    have hd := hasDerivAt_gap_of_off_diagonal hne
      (cost_differentiableAt hmem (cost_argument_pos ht.2 hmem))
    have hz' : gapStationaryEquation (fun _ => a t) (t, B t) = 0 := by
      simpa only [gapStationaryEquation, ← hEq] using hz
    have hstat : HasDerivAt (quadraticGapQuotient (normalizedCost t) (a t)) 0 (B t) := by
      simpa only [hz', zero_div] using hd
    have hmin := local_minimum_of_stationarity hconv.convexOn hmem hstat
    exact hconv.eq_of_isMinOn hmin (hoptB t ht).2 hmem (hoptB t ht).1
  let K (t : ℝ) := (normalizedCost t (B t) - normalizedCost t (A t)) / (B t - A t)^2
  have hKa := cost_along_analytic ht₀.2 hAs (hA.symm ▸ ha)
  have hKb := cost_along_analytic ht₀.2 hBs (hB.symm ▸ hb)
  have hden : (B t₀ - A t₀)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hsep.ne)
  have hKs : ContDiffAt ℝ ω K t₀ := by unfold K; fun_prop
  refine ⟨A, B, K, hAs.analyticAt, hBs.analyticAt, hKs.analyticAt, hAe, hBe, ?_⟩
  filter_upwards [hAe, hBe, hBA.filter_mono nhdsWithin_le_nhds] with t ha' hb' hlt
  have hne : b t ≠ a t := by rw [← ha', ← hb']; exact hlt.ne
  simp only [K, ha', hb', quadraticGapQuotient, ite_eq_right hne]

private theorem analytic_on_open_neighborhood {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 1)
    (a b : ℝ → ℝ)
    (hoptA : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hoptB : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    ∃ (U : Set ℝ) (A B K : ℝ → ℝ), IsOpen U ∧ t₀ ∈ U ∧
      AnalyticOnNhd ℝ A U ∧ AnalyticOnNhd ℝ B U ∧ AnalyticOnNhd ℝ K U ∧
      ∀ t ∈ U ∩ Ioc (0 : ℝ) 1,
        A t = a t ∧ B t = b t ∧ K t = quadraticGapQuotient (normalizedCost t) (a t) (b t) := by
  obtain ⟨A, B, K, hA, hB, hK, hAe, hBe, hKe⟩ :=
    analytic_at_for_selections ht₀ a b hoptA hoptB
  have hEq := eventually_nhdsWithin_iff.mp (hAe.and (hBe.and hKe))
  have hLocal := hA.eventually_analyticAt.and
    (hB.eventually_analyticAt.and (hK.eventually_analyticAt.and hEq))
  obtain ⟨U, hU, hOpen, htU⟩ := mem_nhds_iff.mp hLocal
  exact ⟨U, A, B, K, hOpen, htU, fun _ h => (hU h).1, fun _ h => (hU h).2.1,
    fun _ h => (hU h).2.2.1, fun _ h => (hU h.1).2.2.2 h.2⟩

/-- At each allowed scale the two optimal ratios and attained coefficient extend analytically. -/
theorem optimizer_analytic_at_positive :
    let profile := normalizedCost
    ∀ t₀ ∈ Ioc (0 : ℝ) 1,
      ∃ (U : Set ℝ) (A B K : ℝ → ℝ), IsOpen U ∧ t₀ ∈ U ∧
        AnalyticOnNhd ℝ A U ∧ AnalyticOnNhd ℝ B U ∧ AnalyticOnNhd ℝ K U ∧
        ∀ t ∈ U ∩ Ioc (0 : ℝ) 1,
          (A t ∈ Ioo 0 1 ∧ B t ∈ Ioo 0 1 ∧
            IsMinOn (profile t) (Ioo 0 1) (A t) ∧
            IsMinOn (quadraticGapQuotient (profile t) (A t)) (Ioo 0 1) (B t)) ∧
          (∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
            IsMinOn (profile t) (Ioo 0 1) a →
            IsMinOn (quadraticGapQuotient (profile t) a) (Ioo 0 1) b →
            A t = a ∧ B t = b) ∧
          K t = quadraticGapQuotient (profile t) (A t) (B t) := by
  dsimp only
  intro t₀ ht₀
  have hchoices (t : ℝ) : ∃ a b : ℝ, t ∈ Ioc 0 1 →
      (a ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) a) ∧
      (b ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) := by
    by_cases ht : t ∈ Ioc 0 1
    · obtain ⟨a, ha, hopt, _, b, hb, _⟩ := scale_gap_quotient_unique ht
      have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2/3).trans ha.1, ha.2⟩
      exact ⟨a, b, fun _ => ⟨⟨ha', normalize_minimizer ht ha' ((hopt (a, 1)).2 rfl).2⟩, hb⟩⟩
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose a b hmin using hchoices
  obtain ⟨U, A, B, K, hOpen, htU, hA, hB, hK, hEq⟩ :=
    analytic_on_open_neighborhood ht₀ a b (fun t ht => (hmin t ht).1) (fun t ht => (hmin t ht).2)
  refine ⟨U, A, B, K, hOpen, htU, hA, hB, hK, ?_⟩
  intro t ht
  obtain ⟨hAe, hBe, hKe⟩ := hEq t ht
  obtain ⟨⟨ha, ham⟩, hb, hbm⟩ := hmin t ht.2
  rw [hAe, hBe]
  refine ⟨⟨ha, hb, ham, hbm⟩, ?_, hKe⟩
  intro u v hu hv hum hvm
  have heu := (normalizedCost_strictConvex ht.2).eq_of_isMinOn ham hum ha hu
  refine ⟨heu, ?_⟩
  rw [← heu] at hvm
  exact (scaleGap_strictConvex ht.2 ha ham).eq_of_isMinOn hbm hvm hb hv

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
