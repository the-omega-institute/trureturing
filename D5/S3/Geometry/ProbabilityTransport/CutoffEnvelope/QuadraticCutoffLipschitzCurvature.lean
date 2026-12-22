/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffLipschitzCurvature
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffLipschitzCurvature
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Infer the ordinary curvature limit from Lipschitz densities and quadratic primitives. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped NNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem density_rate_of_lipschitz_primitive {P g : ℝ → ℝ}
    {δ c : ℝ} {M : ℝ≥0} (hδ : 0 < δ)
    (hD : ∀ t : ℝ, HasDerivAt P (g t) t)
    (hLip : LipschitzOnWith M g (Icc 0 δ))
    (hP : Tendsto (fun t : ℝ => P t / t ^ 2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => g t / t) (𝓝[>] 0) (𝓝 (2 * c)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η := ε / (4 * ((M : ℝ) + |c| + 1))
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  have hη : 0 < η := div_pos hε (by positivity)
  have hηBudget : η * (4 * ((M : ℝ) + |c| + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have hηquarter : (M : ℝ) * η + |c| * η ≤ ε / 4 := by
    nlinarith [abs_nonneg c]
  have hscale : Tendsto (fun t : ℝ => (1 + η) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    have h := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul (1 + η)
    refine ⟨by simpa only [mul_zero, id_eq] using h, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos (by positivity) ht
  let S := fun t : ℝ => (P ((1 + η) * t) - P t) / (η * t ^ 2)
  have hS : Tendsto S (𝓝[>] 0) (𝓝 (2 * c + c * η)) := by
    have h := (((hP.comp hscale).const_mul ((1 + η) ^ 2)).sub hP).div_const η
    have hlim : (((1 + η) ^ 2 * c - c) / η : ℝ) = 2 * c + c * η := by
      field_simp [hη.ne']
      ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [S, Function.comp_def]
    field_simp [ht.ne', hη.ne', (show 1 + η ≠ 0 by positivity)]
  have hsmall := Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (1 + η) by positivity)
  filter_upwards [hsmall, Metric.tendsto_nhds.1 hS (ε / 2) (by positivity)] with t ht hs
  have htpos : 0 < t := ht.1
  have htupper : t * (1 + η) < δ := (lt_div_iff₀ (by positivity)).mp ht.2
  have htspan : t < (1 + η) * t := by nlinarith
  obtain ⟨z, hz, hzs⟩ :=
    exists_hasDerivAt_eq_slope P g htspan (fun z _ => (hD z).continuousAt.continuousWithinAt)
      (fun z _ => hD z)
  have hzleft : t ≤ z := hz.1.le
  have hzright : z ≤ (1 + η) * t := hz.2.le
  have htz : t ∈ Icc 0 δ := ⟨htpos.le, by linarith [mul_comm t (1 + η)]⟩
  have hzz : z ∈ Icc 0 δ := ⟨htpos.le.trans hzleft, by linarith [mul_comm t (1 + η)]⟩
  have hgl := (lipschitzOnWith_iff_dist_le_mul.mp hLip) t htz z hzz
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzleft)] at hgl
  have hdiff : |g t - g z| ≤ (M : ℝ) * (η * t) :=
    hgl.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
  have hsz : S t = g z / t := by
    rw [hzs]
    dsimp [S]
    have hh : (1 + η) * t - t = η * t := by ring
    rw [hh]
    field_simp [hη.ne', htpos.ne']
  rw [Real.dist_eq]
  rw [Real.dist_eq, hsz] at hs
  have hdist : |g t / t - g z / t| ≤ (M : ℝ) * η := by
    rw [← sub_div, abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
    simpa only [mul_assoc] using hdiff
  calc
    |g t / t - 2 * c| ≤ |g t / t - g z / t| + |g z / t - 2 * c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g t / t - g z / t) (g z / t - 2 * c)
    _ ≤ |g t / t - g z / t| + (|g z / t - (2 * c + c * η)| + |c| * η) := by
      have hb := abs_add_le (g z / t - (2 * c + c * η)) (c * η)
      rw [abs_mul c η, abs_of_pos hη] at hb
      rw [show g z / t - (2 * c + c * η) + c * η = g z / t - 2 * c by ring] at hb
      exact add_le_add_right hb _
    _ < ε := by linarith

private theorem quadratic_cutoff_curvature_of_lipschitz_extension {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {δ cL cR : ℝ} {ML MR : ℝ≥0} (hδ : 0 < δ) (hcL : 0 < cL) (hcR : 0 < cR)
    (hL : LipschitzOnWith ML (fun t : ℝ => f (-1 + t)) (Icc 0 δ))
    (hR : LipschitzOnWith MR f (Icc 0 δ))
    (hPL : Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (hPR : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let C := densityCap hf
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    ContDiffAt ℝ 2 H 1 ∧ HasDerivAt (deriv H) (B / 2) 1 ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (1 - s) ∧
      DifferentiableAt ℝ (deriv H) (1 - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (cL ^ (-(2 : ℝ)⁻¹) + cR ^ (-(2 : ℝ)⁻¹)) ^ (-(2 : ℝ)))) := by
  dsimp only
  have hDL (t : ℝ) : HasDerivAt (fun u : ℝ => ∫ x in (-1 : ℝ)..(-1 + u), f x)
      (f (-1 + t)) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (-1) (-1 + t))
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa only [mul_one, Function.comp_def] using h.comp t ((hasDerivAt_id t).const_add (-1))
  have hDR (t : ℝ) : HasDerivAt (fun u : ℝ => ∫ x in (0 : ℝ)..u, f x) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hdenL := density_rate_of_lipschitz_primitive hδ hDL hL hPL
  have hdenR := density_rate_of_lipschitz_primitive hδ hDR hR hPR
  have hpow (t : ℝ) : t ^ ((2 : ℝ) - 1) = t := by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hdenL' : Tendsto (fun t : ℝ => f (-1 + t) / t ^ ((2 : ℝ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * cL)) := by simpa only [hpow] using hdenL
  have hdenR' : Tendsto (fun t : ℝ => f (0 + t) / t ^ ((2 : ℝ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * cR)) := by simpa only [zero_add, hpow] using hdenR
  have hr : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hSecond := quadratic_cutoff_boundary_curvature_power hf.continuousOn
    (fun x _ => hn x) (C := densityCap hf) rfl hr rfl (show 0 < 2 * cL by positivity)
    (show 0 < 2 * cR by positivity) hdenL' hdenR'
  dsimp only at hSecond
  simp only [sub_zero, max_self, ite_true, hpow, zero_add, one_mul,
    show 2 * cL / 2 = cL by ring, show 2 * cR / 2 = cR by ring] at hSecond

  have ht : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDensityZero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hm := hdenR.mul ht
    rw [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    simp only [id_eq, div_mul_cancel₀ _ htpos.ne']
  have hfzero : f 0 = 0 := tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hDensityZero
  have hAnchor := quadratic_cutoff_boundary_smoothness hf.continuousOn (fun x _ => hn x)
    (C := densityCap hf) rfl hr rfl
  dsimp only at hAnchor
  simp only [sub_zero, hfzero, mul_zero] at hAnchor
  refine ⟨hAnchor.1.mpr True.intro, hAnchor.2 True.intro, ?_, hSecond.2⟩
  have harg : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero, id_eq] using ht.const_sub (1 : ℝ)
  have hSmooth := (hAnchor.1.mpr True.intro).eventually (by norm_num)
  filter_upwards [harg.eventually hSmooth, hSecond.1] with s hs h2
  exact ⟨hs.differentiableAt (by norm_num), h2⟩


/-- Quadratic incoming primitive limits and local Lipschitz densities determine
the ordinary curvature excess for the fixed-budget cutoff. Only the
restriction of the density to the cap carrier is used. -/
theorem quadratic_cutoff_curvature_of_lipschitz {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {δ cL cR : ℝ} {ML MR : ℝ≥0} (hδ : 0 < δ) (hcL : 0 < cL) (hcR : 0 < cR)
    (hL : LipschitzOnWith ML (fun t : ℝ => f (-1 + t)) (Icc 0 δ))
    (hR : LipschitzOnWith MR f (Icc 0 δ))
    (hPL : Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (hPR : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    ContDiffAt ℝ 2 H 1 ∧ HasDerivAt (deriv H) (B / 2) 1 ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (1 - s) ∧
      DifferentiableAt ℝ (deriv H) (1 - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (cL ^ (-(2 : ℝ)⁻¹) + cR ^ (-(2 : ℝ)⁻¹)) ^ (-(2 : ℝ)))) := by
  let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → ℝ := fun x => f (project x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hgn (x : ℝ) : 0 ≤ g x := hn (project x) (project x).property
  have heq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = f x := by
    simp [g, project, projIcc_of_mem _ hx]
  have hcap : C = densityCap hg := by
    apply FiniteMeasure.toMeasure_injective
    rw [hC]
    change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp [heq x hx]
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hdδ : d ≤ δ := min_le_left _ _
  have hd1 : d ≤ 1 := min_le_right _ _
  have hleftMem {t : ℝ} (ht : t ∈ Icc 0 d) : -1 + t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrightMem {t : ℝ} (ht : t ∈ Icc 0 d) : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1], ht.2.trans hd1⟩
  have hLg : LipschitzOnWith ML (fun t : ℝ => g (-1 + t)) (Icc 0 d) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simp only [heq _ (hleftMem hx), heq _ (hleftMem hy)]
    exact (lipschitzOnWith_iff_dist_le_mul.mp hL) x ⟨hx.1, hx.2.trans hdδ⟩ y
      ⟨hy.1, hy.2.trans hdδ⟩
  have hRg : LipschitzOnWith MR g (Icc 0 d) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [heq x (hrightMem hx), heq y (hrightMem hy)]
    exact (lipschitzOnWith_iff_dist_le_mul.mp hR) x ⟨hx.1, hx.2.trans hdδ⟩ y
      ⟨hy.1, hy.2.trans hdδ⟩
  have hPLg : Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), g x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cL) := by
    refine hPL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [ht.1] : (-1 : ℝ) ≤ -1 + t)]
    exact fun x hx => (heq x ⟨hx.1, by linarith [hx.2, ht.2]⟩).symm
  have hPRg : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cR) := by
    refine hPR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1.le]
    exact fun x hx => (heq x ⟨by linarith [hx.1], hx.2.trans (ht.2.le.trans hd1)⟩).symm
  subst C
  exact quadratic_cutoff_curvature_of_lipschitz_extension hg hgn hd hcL hcR hLg hRg hPLg hPRg

end CostTransport.CutoffEnvelope
