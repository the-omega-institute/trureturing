/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Slope]
   utility: none
   digest: The scale-one outer root has a positive second-order displacement. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature

/-! The inner first-order condition cancels the inner motion in the outer stationarity quotient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder

open Filter Set
open scoped ContDiff Topology
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open WeightedTransitionAnalytic
  (innerEquation inner_minimizer_stationary outerDenom outerNumer weighted_optimizer_root_analytic)
open WeightedTransitionInnerCurvature (inner_cost_first_order_at_threshold scaleOneInnerCost_analytic)
open WeightedTransitionOuterRegularity (analytic_root_hasDeriv)
open WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos weighted_optimal_right_parameters
    weighted_outer_quadratic_gap weighted_outer_root_stationary)

private theorem stationarity_quotient_hasDeriv {X Q A : ℝ → ℝ} {x a b C α : ℝ}
    (hx : X 0 = x) (hq : Q 0 = 0)
    (hX : HasDerivAt X a 0) (hQ : HasDerivAt Q C 0)
    (hA : HasDerivAt A b x) (hs : 0 < 1 - x)
    (hstat : (1 - x) * b = -A x - α / 4)
    (hDpos : 0 < 4 * A x + α * (2 - x))
    (hC : C = (1 - x) / (4 * A x + α * (2 - x))) :
    let s := 1 - x
    let D := 4 * A x + α * (2 - x)
    let v := fun t => 1 - Q t ^ 2
    let den := fun t => α * (1 - X t - Q t ^ 2) / (2 * v t ^ 2) +
      2 * (A (X t) + α / (4 * v t))
    let num := fun t => (1 + Q t) * (1 + 3 * Q t) * (1 - X t - Q t ^ 2) /
      (2 * v t ^ 3) + 2 * Q t * ((1 + Q t) / (2 * v t ^ 2))
    HasDerivAt (fun t => num t / den t) (2 * s * (2 * s + 1) / D ^ 2) 0 := by
  dsimp only
  let s := 1 - x
  let D := 4 * A x + α * (2 - x)
  let v : ℝ → ℝ := fun t => 1 - Q t ^ 2
  let gap : ℝ → ℝ := fun t => 1 - X t - Q t ^ 2
  let den : ℝ → ℝ := fun t => α * gap t / (2 * v t ^ 2) + 2 * (A (X t) + α / (4 * v t))
  let num : ℝ → ℝ := fun t => (1 + Q t) * (1 + 3 * Q t) * gap t /
      (2 * v t ^ 3) + 2 * Q t * ((1 + Q t) / (2 * v t ^ 2))
  change HasDerivAt (fun t => num t / den t) (2 * s * (2 * s + 1) / D ^ 2) 0
  have hqSq : HasDerivAt (fun t => Q t ^ 2) 0 0 := by simpa [hq] using hQ.fun_pow 2
  have hv : HasDerivAt v 0 0 := by simpa [v] using hqSq.const_sub (1 : ℝ)
  have hg : HasDerivAt gap (-a) 0 := by
    simpa [gap] using (hX.const_sub (1 : ℝ)).fun_sub hqSq
  have hv₀ : v 0 = 1 := by simp [v, hq]
  have hg₀ : gap 0 = s := by simp [gap, hq, hx, s]
  have hv₂ : HasDerivAt (fun t => 2 * v t ^ 2) 0 0 := by
    simpa using (hv.fun_pow 2).const_mul (2 : ℝ)
  have hv₃ : HasDerivAt (fun t => 2 * v t ^ 3) 0 0 := by
    simpa using (hv.fun_pow 3).const_mul (2 : ℝ)
  have hv₄ : HasDerivAt (fun t => 4 * v t) 0 0 := by simpa using hv.const_mul (4 : ℝ)
  have hv₂ne : 2 * v 0 ^ 2 ≠ 0 := by norm_num [hv₀]
  have hv₃ne : 2 * v 0 ^ 3 ≠ 0 := by norm_num [hv₀]
  have hv₄ne : 4 * v 0 ≠ 0 := by norm_num [hv₀]
  have hAcomp : HasDerivAt (fun t => A (X t)) (b * a) 0 := (hx ▸ hA).comp 0 hX
  have ht : HasDerivAt (fun t => α / (4 * v t)) 0 0 := by
    simpa using (hasDerivAt_const 0 α).fun_div hv₄ hv₄ne
  have hd : HasDerivAt den (-(D / 2) / s * a) 0 := by
    convert (((hg.const_mul α).fun_div hv₂ hv₂ne).fun_add
      ((hAcomp.fun_add ht).const_mul (2 : ℝ))) using 1
    simp only [hv₀, one_pow, mul_one, add_zero, mul_zero, sub_zero, D, s]
    field_simp [hs.ne']
    linear_combination -4 * a * hstat
  have hN : HasDerivAt num ((2 * s + 1) * C - a / 2) 0 := by
    have hP := ((((hQ.const_add 1).fun_mul ((hQ.const_mul 3).const_add 1)).fun_mul hg)
      ).fun_div hv₃ hv₃ne
    have hW := (hQ.const_add 1).fun_div hv₂ hv₂ne
    convert hP.fun_add ((hQ.const_mul 2).fun_mul hW) using 1
    simp [hq, hv₀, hg₀]
    ring
  have hd₀ : den 0 = D / 2 := by
    dsimp only [den, D]
    rw [hv₀, hg₀, hx]
    norm_num [s]
    ring
  have hn₀ : num 0 = s / 2 := by simp [num, hv₀, hg₀, hq]
  have hdne : den 0 ≠ 0 := by
    rw [hd₀]
    exact (div_pos hDpos (by norm_num)).ne'
  convert hN.fun_div hd hdne using 1
  rw [hd₀, hn₀]
  rw [show C = s / D from hC]
  have hsne : s ≠ 0 := hs.ne'
  have hDne : D ≠ 0 := hDpos.ne'
  field_simp [hsne, hDne]
  ring

/-- The actual unit-scale outer root has a strictly positive second-order
coefficient at the tolerance threshold. -/
theorem weighted_outer_root_second_order {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    0 < E ∧ Tendsto (fun δ => (√(1 - (opt δ).2) - C * δ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 E) := by
  dsimp only
  let x := (opt 0).1
  let s := 1 - x
  let A := scaleOneInnerCost α β
  let D := 4 * A x + α * (2 - x)
  let C := s / D
  let E := 2 * s * (2 * s + 1) / D ^ 2
  change 0 < E ∧ Tendsto _ _ (𝓝 E)
  have hzero := hopt 0 ⟨le_rfl, hα.le⟩
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  have hs : 0 < s := sub_pos.mpr hx.2
  have hA := scaleOneInnerCost_pos hα.le hβ hx.1 hx.2
  have hD : 0 < D := by
    dsimp only [D, A]
    exact add_pos (by positivity) (mul_pos hα (by linarith [hx.2]))
  have hbaseOuter : (opt 0).2 = 1 := by
    have he := hzero
    rw [sub_zero] at he
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ (opt 0) he
  have hinner := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, √(1 - (opt 0).2))) = 0 at hinner
  rw [hbaseOuter, sub_self, Real.sqrt_zero] at hinner
  have hstat := inner_cost_first_order_at_threshold hx.1 hx.2 hinner
  obtain ⟨_, hlim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hopt
  obtain ⟨P, hP, hP₀, hPright⟩ := weighted_optimizer_root_analytic hα hβ opt hopt
  let X := fun t => (P t).1
  let Q := fun t => (P t).2
  have hx₀ : X 0 = x := by
    simpa only using congrArg Prod.fst hP₀
  have hq₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hX : ContDiffAt ℝ ω X 0 := contDiffAt_fst.comp 0 hP.contDiffAt
  have hQ : ContDiffAt ℝ ω Q 0 := contDiffAt_snd.comp 0 hP.contDiffAt
  have hQright : Q =ᶠ[𝓝[>] (0 : ℝ)] fun δ => √(1 - (opt δ).2) :=
    hPright.mono (fun _ h => congrArg Prod.snd h)
  have hQC : HasDerivAt Q C 0 :=
    analytic_root_hasDeriv (hQ.differentiableAt (by simp)) hq₀ hQright hlim
  have hAd : DifferentiableAt ℝ A x :=
    ((scaleOneInnerCost_analytic (α := α) (β := β) hx.1 hx.2).differentiableAt (by simp))
  let R : ℝ → ℝ := fun t => outerNumer (X t) (Q t) / outerDenom α β (X t) (Q t)
  have hR : HasDerivAt R E 0 :=
    stationarity_quotient_hasDeriv hx₀ hq₀ (hX.differentiableAt (by simp)).hasDerivAt
      hQC hAd.hasDerivAt hs hstat hD rfl
  have hdo : outerDenom α β (X 0) (Q 0) = D / 2 := by
    rw [hx₀, hq₀]
    norm_num [outerDenom, D, A]
    ring
  have hn : outerNumer (X 0) (Q 0) = s / 2 := by simp [outerNumer, hx₀, hq₀, s]
  have hR₀ : R 0 = C := by
    dsimp only [R, C]
    rw [hdo, hn]
    field_simp
  have hden : ContinuousAt (fun t => outerDenom α β (X t) (Q t)) 0 := by
    unfold outerDenom
    have hAX : ContinuousAt (fun t => scaleOneInnerCost α β (X t)) 0 :=
      (hx₀ ▸ hAd.continuousAt).comp hX.continuousAt
    fun_prop (disch := simp [hq₀])
  have hden₀ : outerDenom α β (X 0) (Q 0) ≠ 0 :=
    hdo.symm ▸ (div_pos hD (by norm_num)).ne'
  have hdenPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), outerDenom α β (X t) (Q t) ≠ 0 :=
    (hden.tendsto.eventually (isOpen_compl_singleton.mem_nhds hden₀)).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), √(1 - (opt t).2) = t * R t := by
    filter_upwards [hPright, hdenPos, weighted_optimal_right_parameters hα] with t hp hd ht
    have ho := hopt t ⟨ht.1.le, ht.2⟩
    have he := weighted_outer_root_stationary hα.le hβ ht ho.1 ho.2
    have hxt : X t = (opt t).1 := by
      simpa only using congrArg Prod.fst hp
    have hqt : Q t = √(1 - (opt t).2) := congrArg Prod.snd hp
    change √(1 - (opt t).2) * outerDenom α β (opt t).1 (√(1 - (opt t).2)) =
      t * outerNumer (opt t).1 (√(1 - (opt t).2)) at he
    rw [← hxt, ← hqt] at he
    rw [← hqt]
    exact (eq_div_iff hd).2 he |>.trans (mul_div_assoc _ _ _)
  refine ⟨by positivity, ?_⟩
  have hT := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    hR.hasDerivWithinAt
  apply hT.congr'
  filter_upwards [hright, self_mem_nhdsWithin] with t ht hpos
  have htne := (show 0 < t from hpos).ne'
  change slope R 0 t = (√(1 - (opt t).2) - C * t) / t ^ 2
  rw [slope_def_field, hR₀, sub_zero, ht]
  field_simp [htne]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
