/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitContDiff]
   utility: none
   digest: The weighted scale-one optimal inner depth is C¹ with positive threshold slope. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LeftRight

/-!
# The inner depth across the weighted endpoint

The left endpoint slice and the right signed-root branch have matching inner-depth slopes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold

open Filter Set
open scoped Topology ContDiff
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open AnchoredSamplingOptimizerPaths (scalar_map_invertible)
open WeightedTransitionQuadratic (weighted_optimal_right_parameters)
open WeightedTransitionAnalytic
  (baselineCost_deriv2_pos signedCost innerEquation signedCost_analytic innerEquation_analytic
    innerEquation_baseline stationary_inner_axis stationary_outer_axis
    inner_minimizer_stationary weighted_optimizer_root_analytic)

private def endpointEffect (x : ℝ) : ℝ :=
  (8 - 2 * x) / (2 * (1 - x))

private theorem endpointEffect_hasDeriv {x : ℝ} (hx : x < 1) :
    HasDerivAt endpointEffect (3 / (1 - x) ^ 2) x := by
  have hn := ((hasDerivAt_id x).const_mul 2).const_sub 8
  have hd := ((hasDerivAt_id x).const_sub 1).const_mul 2
  have hne := (sub_pos.mpr hx).ne'
  convert hn.fun_div hd (mul_ne_zero (by norm_num) hne) using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp [hne]
    ring

private theorem endpointEffect_deriv_hasDeriv {x : ℝ} (hx : x < 1) :
    HasDerivAt (deriv endpointEffect) (6 / (1 - x) ^ 3) x := by
  have hne := (sub_pos.mpr hx).ne'
  have hpower := ((hasDerivAt_id x).const_sub 1).fun_pow 2
  have hdiv := (hasDerivAt_const x (3 : ℝ)).fun_div hpower (pow_ne_zero 2 hne)
  have hf : HasDerivAt (fun y : ℝ => 3 / (1 - y) ^ 2) (6 / (1 - x) ^ 3) x := by
    convert hdiv using 1
    all_goals simp only [id_eq, zero_mul, zero_sub]
    field_simp [hne]
    ring
  apply hf.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (endpointEffect_hasDeriv hy).deriv

private def endpointCost (f : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  f x - δ * endpointEffect x

private theorem endpointCost_parameter_axis {f : ℝ → ℝ} {x : ℝ} (hx : x < 1)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun δ : ℝ => deriv (endpointCost f δ) x) (-(3 / (1 - x) ^ 2)) 0 := by
  have he : (fun δ : ℝ => deriv (endpointCost f δ) x) =
      (fun δ : ℝ => deriv f x - δ * (3 / (1 - x) ^ 2)) := by
    funext δ
    exact (hf.hasDerivAt.sub ((endpointEffect_hasDeriv hx).const_mul δ)).deriv
  rw [he]
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (3 / (1 - x) ^ 2)).const_sub (deriv f x)

private theorem endpointCost_strictConvex {f : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 0)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcurv : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv f) x) :
    StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (endpointCost f δ) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · intro x hx
    have hd := (hf x hx).hasDerivAt.sub ((endpointEffect_hasDeriv hx.2).const_mul δ)
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    have he : deriv (endpointCost f δ) =ᶠ[𝓝 x]
        fun y => deriv f y - δ * deriv endpointEffect y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hd := (endpointEffect_hasDeriv hy.2).differentiableAt.hasDerivAt
      exact ((hf y hy).hasDerivAt.sub (hd.const_mul δ)).deriv
    have hd := (differentiableAt_of_deriv_ne_zero (hcurv x hx).ne').hasDerivAt
    change 0 < deriv (deriv (endpointCost f δ)) x
    have hdCost := hd.sub ((endpointEffect_deriv_hasDeriv hx.2).const_mul δ)
    rw [(hdCost.congr_of_eventuallyEq he).deriv]
    have hpos : 0 ≤ 6 / (1 - x) ^ 3 := by
      have hgap := sub_pos.mpr hx.2
      positivity
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hδ hpos).trans_lt (hcurv x hx))
private theorem signedCost_zero_root (α β δ x : ℝ) :
    signedCost α β (δ, (x, 0)) = endpointCost (fun y => signedCost α β (0, (y, 0))) δ x := by
  simp only [signedCost, endpointCost, endpointEffect, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero, one_pow, zero_mul, add_zero, mul_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem baseline_signed_diff {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun y : ℝ => signedCost α β (0, (y, 0))) x := by
  have hs := signedCost_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
    (by simpa using hx.2)
  exact (hs.comp x (show ContDiffAt ℝ ω (fun y : ℝ => ((0 : ℝ), (y, (0 : ℝ)))) x by fun_prop)
    ).differentiableAt (by simp)

private theorem baseline_signed_deriv2_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (fun y : ℝ => signedCost α β (0, (y, 0)))) x := by
  have he : deriv (fun y : ℝ => signedCost α β (0, (y, 0))) =ᶠ[𝓝 x]
      deriv (fun y : ℝ => weightedCost α β α 1 y 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact innerEquation_baseline hα hβ hy
  rw [he.deriv_eq]
  exact baselineCost_deriv2_pos hα hβ hx

private theorem innerEquation_parameter_axis {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun δ : ℝ => innerEquation α β (δ, (x, 0))) (-(3 / (1 - x) ^ 2)) 0 := by
  have he : (fun δ : ℝ => innerEquation α β (δ, (x, 0))) =
      fun δ => deriv (endpointCost (fun y => signedCost α β (0, (y, 0))) δ) x := by
    funext δ
    unfold innerEquation
    rw [funext (signedCost_zero_root α β δ)]
  rw [he]
  exact endpointCost_parameter_axis hx.2 (baseline_signed_diff hx)

private theorem left_branch {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    ∃ Y : ℝ → ℝ, Y 0 = (opt 0).1 ∧ ContDiffAt ℝ ω Y 0 ∧
      (fun δ => (opt δ).1) =ᶠ[𝓝[<] (0 : ℝ)] Y ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), innerEquation α β (δ, (Y δ, 0)) = 0) := by
  let x := (opt 0).1
  have hm₀ := hopt 0 hα.le
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hm₀.1.1, hm₀.1.2.1.trans_le hm₀.1.2.2⟩
  have hend (δ : ℝ) (hδ : δ ≤ 0) : (opt δ).2 = 1 := by
    have hgal : α ≤ α - δ := by linarith
    have hg : 0 ≤ α - δ := hα.le.trans hgal
    exact (weighted_outer_endpoint_criterion hα.le hβ hg).2.1.mpr hgal
      1 ⟨zero_lt_one, le_rfl⟩ (opt δ) (hopt δ (hδ.trans hα.le))
  have hzero : innerEquation α β (0, (x, 0)) = 0 := by
    have h := inner_minimizer_stationary hα hβ hα.le hm₀.1 hm₀.2
    simpa [x, hend 0 le_rfl] using h
  let F : ℝ × ℝ → ℝ := fun p => innerEquation α β (p.1, (p.2, 0))
  have hF : ContDiffAt ℝ ω F (0, x) := by
    have hA := innerEquation_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
      (by simpa using hx.2)
    exact hA.comp (0, x)
      (show ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, (p.2, (0 : ℝ)))) (0, x) by fun_prop)
  let L := fderiv ℝ F (0, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have ha : L 1 = deriv (deriv (fun y => weightedCost α β α 1 y 1)) x := by
    obtain ⟨a, _, hd⟩ := stationary_inner_axis hα hβ hx
    have hd' : HasDerivAt (fun y => F (0, y)) a x := hd.fst
    have hactual := ((hF.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (0 : ℝ) x)).hasDerivAt
    have ha₀ : a = deriv (deriv (fun y => weightedCost α β α 1 y 1)) x := by
      have he : (fun y => F (0, y)) =ᶠ[𝓝 x] deriv (fun y => weightedCost α β α 1 y 1) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact innerEquation_baseline hα hβ hy
      exact hd'.deriv.symm.trans he.deriv_eq
    exact (hactual.deriv.symm.trans hd'.deriv).trans ha₀
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hL : L.IsInvertible :=
    scalar_map_invertible (by rw [ha]; exact (baselineCost_deriv2_pos hα hβ hx).ne')
  let Y := hF.implicitFunction hn hL
  have hY : ContDiffAt ℝ ω Y 0 := hF.contDiffAt_implicitFunction hn hL
  have hY₀ : Y 0 = x := hF.implicitFunction_apply_self hn hL
  have hYS : ∀ᶠ δ in 𝓝 (0 : ℝ), innerEquation α β (δ, (Y δ, 0)) = 0 := by
    change ∀ᶠ δ in 𝓝 (0 : ℝ), F (δ, Y δ) = 0
    have hF₀ : F (0, x) = 0 := hzero
    simpa only [hF₀] using hF.eventually_apply_implicitFunction hn hL
  refine ⟨Y, hY₀, hY, ?_, hYS⟩
  have hYdom : ∀ᶠ δ in 𝓝 (0 : ℝ), Y δ ∈ Ioo (0 : ℝ) 1 :=
    hY.continuousAt.tendsto.eventually (hY₀.symm ▸ Ioo_mem_nhds hx.1 hx.2)
  filter_upwards [self_mem_nhdsWithin, hYdom.filter_mono nhdsWithin_le_nhds,
    hYS.filter_mono nhdsWithin_le_nhds] with δ hδ hdom hstat
  have hm := hopt δ (hδ.le.trans hα.le)
  have hoptS := inner_minimizer_stationary hα hβ (hδ.le.trans hα.le) hm.1 hm.2
  rw [hend δ hδ.le, sub_self, Real.sqrt_zero] at hoptS
  let baseline := fun y : ℝ => signedCost α β (0, (y, 0))
  have hc := endpointCost_strictConvex (f := baseline) hδ.le
    (fun _ => baseline_signed_diff) (fun _ => baseline_signed_deriv2_pos hα hβ)
  have hdi (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (endpointCost baseline δ) y :=
    ((baseline_signed_diff hy).hasDerivAt.sub ((endpointEffect_hasDeriv hy.2).const_mul δ)
      ).differentiableAt
  have he (y : ℝ) : innerEquation α β (δ, (y, 0)) = deriv (endpointCost baseline δ) y :=
    congrArg (fun g : ℝ → ℝ => deriv g y) (funext (signedCost_zero_root α β δ))
  refine (hc.strictMonoOn_deriv hdi).injOn ⟨hm.1.1, hm.1.2.1.trans_le hm.1.2.2⟩ hdom ?_
  rw [← he, ← he, hoptS, hstat]

private theorem inner_slope_of_stationarity {F : ℝ × (ℝ × ℝ) → ℝ} {x a b : ℝ}
    {s : Set ℝ} {X Q : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (0, (x, 0))) (ha : a ≠ 0)
    (hp : HasDerivAt (fun t : ℝ => F (t, (x, 0))) (-b) 0)
    (hx : HasDerivAt (fun r : ℝ => F (0, (r, 0))) a x)
    (hq : HasDerivAt (fun q : ℝ => F (0, (x, q))) 0 0)
    (hX : DifferentiableAt ℝ X 0) (hQ : DifferentiableAt ℝ Q 0)
    (hX0 : X 0 = x) (hQ0 : Q 0 = 0) (hzero : F (0, (x, 0)) = 0)
    (hs : UniqueDiffWithinAt ℝ s 0)
    (hstat : (fun t => F (t, (X t, Q t))) =ᶠ[𝓝[s] 0] (fun _ => 0)) :
    HasDerivAt X (b / a) 0 := by
  let L := fderiv ℝ F (0, (x, 0))
  have dF : HasFDerivAt F L (0, (x, 0)) := hF.hasFDerivAt
  have he0 : L (1, (0, 0)) = -b := by
    have h := (dF.comp (0 : ℝ) (hasFDerivAt_prodMk_left 0 (x, (0 : ℝ)))).hasDerivAt
    exact h.deriv.symm.trans hp.deriv
  have ds := dF.comp (x, (0 : ℝ)) (hasFDerivAt_prodMk_right (0 : ℝ) (x, (0 : ℝ)))
  have he1 : L (0, (1, 0)) = a := by
    have h := (ds.comp x (hasFDerivAt_prodMk_left x (0 : ℝ))).hasDerivAt
    exact h.deriv.symm.trans hx.deriv
  have he2 : L (0, (0, 1)) = 0 := by
    have h := (ds.comp (0 : ℝ) (hasFDerivAt_prodMk_right x (0 : ℝ))).hasDerivAt
    exact h.deriv.symm.trans hq.deriv
  let curve := fun t : ℝ => (t, (X t, Q t))
  have hc : HasDerivAt curve (1, (deriv X 0, deriv Q 0)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hX.hasDerivAt.prodMk hQ.hasDerivAt)
  have hbase : curve 0 = (0, (x, 0)) := by simp [curve, hX0, hQ0]
  have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hbase.symm ▸ dF) hc
  have hz : HasDerivWithinAt (F ∘ curve) 0 s 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hstat
    simpa only [Function.comp_apply, curve, hX0, hQ0] using hzero
  have hm := hd.hasDerivWithinAt.derivWithin hs
  rw [hz.derivWithin hs] at hm
  have hspl : ((1, (deriv X 0, deriv Q 0)) : ℝ × (ℝ × ℝ)) =
      (1, (0, 0)) + deriv X 0 • ((0, (1, 0)) : ℝ × (ℝ × ℝ)) +
        deriv Q 0 • ((0, (0, 1)) : ℝ × (ℝ × ℝ)) := by
    ext <;> simp
  rw [hspl, map_add, map_add, map_smul, map_smul, he0, he1, he2] at hm
  have hprod : deriv X 0 * a = b := by
    simp only [smul_eq_mul, mul_zero, add_zero] at hm
    linarith only [hm]
  exact (eq_div_iff ha).2 hprod ▸ hX.hasDerivAt

private theorem eventually_of_left_right {P : ℝ → Prop} (h₀ : P 0)
    (hl : ∀ᶠ x in 𝓝[<] (0 : ℝ), P x) (hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), P x) :
    ∀ᶠ x in 𝓝 (0 : ℝ), P x := by
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), P x := by
    rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
    exact ⟨hl, hr⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hne] with x hx
  by_cases h : x = 0
  · simpa only [h] using h₀
  · exact hx h

private theorem eventually_local_eq_on_side {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : f =ᶠ[𝓝[s] (0 : ℝ)] g) :
    ∀ᶠ x in 𝓝[s] (0 : ℝ), f =ᶠ[𝓝 x] g := by
  obtain ⟨u, huo, hu, hsub⟩ := mem_nhdsWithin.mp h
  have hus : u ∩ s ∈ 𝓝[s] (0 : ℝ) := mem_nhdsWithin.mpr ⟨u, huo, hu, Subset.rfl⟩
  filter_upwards [hus] with x hx
  exact mem_of_superset ((huo.inter hs).mem_nhds hx) hsub

set_option maxHeartbeats 2000000 in
-- Elaborating the local Fréchet derivative identities uses several neighborhood filters.
private theorem contDiffAt_one_of_sides {f left right : ℝ → ℝ}
    (hl : f =ᶠ[𝓝[<] (0 : ℝ)] left)
    (hr : f =ᶠ[𝓝[>] (0 : ℝ)] right)
    (hl₀ : f 0 = left 0) (hr₀ : f 0 = right 0)
    (hdl : ContDiffAt ℝ 1 left 0) (hdr : ContDiffAt ℝ 1 right 0)
    (hderiv : deriv left 0 = deriv right 0) :
    ContDiffAt ℝ 1 f 0 ∧ HasDerivAt f (deriv left 0) 0 := by
  have hdl₀ := hdl.differentiableAt_one.hasDerivAt
  have hdr₀ := hdr.differentiableAt_one.hasDerivAt
  have hlf : HasDerivWithinAt f (deriv left 0) (Iio 0) 0 :=
    hdl₀.hasDerivWithinAt.congr_of_eventuallyEq hl hl₀
  have hrf : HasDerivWithinAt f (deriv left 0) (Ioi 0) 0 := by
    rw [hderiv]
    exact hdr₀.hasDerivWithinAt.congr_of_eventuallyEq hr hr₀
  have hf₀ : HasDerivAt f (deriv left 0) 0 :=
    hasDerivAt_iff_tendsto_slope_left_right.2
      ⟨(hasDerivWithinAt_iff_tendsto_slope' (s := Iio (0 : ℝ)) (by simp)).1 hlf,
        (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1 hrf⟩
  have hEl := eventually_local_eq_on_side isOpen_Iio hl
  have hEr := eventually_local_eq_on_side isOpen_Ioi hr
  have hCL := hdl.eventually (by simp)
  have hCR := hdr.eventually (by simp)
  have hDf : ∀ᶠ x in 𝓝 (0 : ℝ), HasFDerivAt f (fderiv ℝ f x) x := by
    apply eventually_of_left_right (P := fun x => HasFDerivAt f (fderiv ℝ f x) x)
      hf₀.differentiableAt.hasFDerivAt
    · filter_upwards [hEl, hCL.filter_mono nhdsWithin_le_nhds] with x he hc
      exact (hc.differentiableAt_one.congr_of_eventuallyEq he).hasFDerivAt
    · filter_upwards [hEr, hCR.filter_mono nhdsWithin_le_nhds] with x he hc
      exact (hc.differentiableAt_one.congr_of_eventuallyEq he).hasFDerivAt
  have hL : fderiv ℝ f 0 = fderiv ℝ left 0 := by
    rw [← toSpanSingleton_deriv, ← toSpanSingleton_deriv, hf₀.deriv]
  have hR : fderiv ℝ f 0 = fderiv ℝ right 0 := by
    rw [← toSpanSingleton_deriv, ← toSpanSingleton_deriv, hf₀.deriv, hderiv]
  have hC₀ : ContinuousAt (fderiv ℝ f) 0 := by
    change Tendsto (fderiv ℝ f) (𝓝 0) (𝓝 (fderiv ℝ f 0))
    rw [← nhdsLE_sup_nhdsGT, Filter.tendsto_sup]
    constructor
    · rw [hL]
      apply ((hdl.continuousAt_fderiv (by simp)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      have hEq := hEl.mono (fun _ he => he.fderiv_eq (𝕜 := ℝ))
      have hW := eventually_nhdsWithin_iff.mp hEq
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hW] with x hx hle
      rcases (show x ≤ (0 : ℝ) from hle).lt_or_eq with hlt | rfl
      · exact (hx hlt).symm
      · exact hL.symm
    · rw [hR]
      exact ((hdr.continuousAt_fderiv (by simp)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hEr.mono fun _ he => (he.fderiv_eq (𝕜 := ℝ)).symm)
  have hCf : ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt (fderiv ℝ f) x := by
    apply eventually_of_left_right hC₀
    · filter_upwards [hEl, hCL.filter_mono nhdsWithin_le_nhds] with x he hc
      have hd := eventually_eventually_nhds.2 he
      refine (hc.continuousAt_fderiv (by simp)).congr (hd.mono fun y h => ?_)
      exact ((show f =ᶠ[𝓝 y] left from h).fderiv_eq (𝕜 := ℝ)).symm
    · filter_upwards [hEr, hCR.filter_mono nhdsWithin_le_nhds] with x he hc
      have hd := eventually_eventually_nhds.2 he
      refine (hc.continuousAt_fderiv (by simp)).congr (hd.mono fun y h => ?_)
      exact ((show f =ᶠ[𝓝 y] right from h).fderiv_eq (𝕜 := ℝ)).symm
  refine ⟨contDiffAt_one_iff.2 ⟨fderiv ℝ f, {x | ContinuousAt (fderiv ℝ f) x} ∩
    {x | HasFDerivAt f (fderiv ℝ f x) x}, inter_mem hCf hDf, ?_, fun x hx => hx.2⟩, hf₀⟩
  exact fun x hx => hx.1.continuousWithinAt

/-- The actual inner depth is continuously differentiable across the scale-one threshold. -/
theorem weighted_inner_threshold_contDiff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let H := deriv (deriv (fun y => weightedCost α β α 1 y 1)) x
    let inner := fun δ => (opt δ).1
    ContDiffAt ℝ 1 inner 0 ∧ HasDerivAt inner (3 / (1 - x) ^ 2 / H) 0 ∧
      0 < deriv inner 0 := by
  dsimp only
  let x := (opt 0).1
  let inner := fun δ => (opt δ).1
  let H := deriv (deriv (fun y => weightedCost α β α 1 y 1)) x
  let b := 3 / (1 - x) ^ 2
  have hm := hopt 0 hα.le
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.1, hm.1.2.1.trans_le hm.1.2.2⟩
  have hH : 0 < H := baselineCost_deriv2_pos hα hβ hx
  have hb : 0 < b := by
    have hgap := sub_pos.mpr hx.2
    dsimp [b]
    positivity
  let F := innerEquation α β
  have hF := (innerEquation_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
    (by simpa using hx.2)).differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => F (t, (x, 0))) (-b) 0 :=
    innerEquation_parameter_axis hx
  have hXaxis : HasDerivAt (fun y : ℝ => F (0, (y, 0))) H x := by
    have he : (fun y : ℝ => F (0, (y, 0))) =ᶠ[𝓝 x]
        deriv (fun y => weightedCost α β α 1 y 1) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact innerEquation_baseline hα hβ hy
    exact (differentiableAt_of_deriv_ne_zero hH.ne').hasDerivAt.congr_of_eventuallyEq he
  have hQaxis : HasDerivAt (fun q : ℝ => F (0, (x, q))) 0 0 := by
    obtain ⟨_, _, hd⟩ := stationary_outer_axis hα hβ hx
    exact hd.fst
  have hv₀ : (opt 0).2 = 1 := by
    have h := hm
    rw [sub_zero] at h
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ (opt 0) h
  have hzero : F (0, (x, 0)) = 0 := by
    have h := inner_minimizer_stationary hα hβ hα.le hm.1 hm.2
    simpa [x, hv₀, F] using h
  obtain ⟨Y, hY₀, hY, hMatchL, hStatL⟩ := left_branch hα hβ opt hopt
  obtain ⟨P, hP, hP₀, hMatchR⟩ := weighted_optimizer_root_analytic hα hβ opt
    (fun δ hδ => hopt δ hδ.2)
  let X := fun δ : ℝ => (P δ).1
  let Q := fun δ : ℝ => (P δ).2
  have hn : (1 : ℕ∞ω) ≤ ω := le_top
  have hX : ContDiffAt ℝ 1 X 0 := (contDiffAt_fst.comp 0 hP.contDiffAt).of_le hn
  have hQ : ContDiffAt ℝ 1 Q 0 := (contDiffAt_snd.comp 0 hP.contDiffAt).of_le hn
  have hY' : ContDiffAt ℝ 1 Y 0 := hY.of_le hn
  have hX₀ : X 0 = x := by
    change (P 0).1 = x
    rw [hP₀]
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hStatR : (fun δ => F (δ, (X δ, Q δ))) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [hMatchR, weighted_optimal_right_parameters hα] with δ he hδ
    have ho := hopt δ hδ.2
    change F (δ, P δ) = 0
    rw [he]
    exact inner_minimizer_stationary hα hβ hδ.2 ho.1 ho.2
  have hSlopeL : HasDerivAt Y (b / H) 0 :=
    inner_slope_of_stationarity hF hH.ne' hp hXaxis hQaxis
      hY'.differentiableAt_one (differentiableAt_const (0 : ℝ)) hY₀ rfl hzero
      (uniqueDiffWithinAt_Iio _)
      (hStatL.filter_mono nhdsWithin_le_nhds)
  have hSlopeR : HasDerivAt X (b / H) 0 :=
    inner_slope_of_stationarity hF hH.ne' hp hXaxis hQaxis
      hX.differentiableAt_one hQ.differentiableAt_one hX₀ hQ₀ hzero
      (uniqueDiffWithinAt_Ioi _) hStatR
  have hMatchX : inner =ᶠ[𝓝[>] (0 : ℝ)] X :=
    hMatchR.mono (fun _ he => (congrArg Prod.fst he).symm)
  obtain ⟨hC, hD⟩ := contDiffAt_one_of_sides hMatchL hMatchX hY₀.symm hX₀.symm hY' hX
    (hSlopeL.deriv.trans hSlopeR.deriv.symm)
  rw [hSlopeL.deriv] at hD
  exact ⟨hC, hD, hD.deriv.symm ▸ div_pos hb hH⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
