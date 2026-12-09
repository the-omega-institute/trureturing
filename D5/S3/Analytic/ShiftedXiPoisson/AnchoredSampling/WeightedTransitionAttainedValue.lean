/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: The optimal scale-one cost has a negative jump in its second derivative. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The weighted value is differentiated by touching it with the cost of its current design. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost)
open AnchoredSampling.WeightedTransitionAnalytic (signedCost)
open AnchoredSampling.WeightedTransitionQuadratic (weightedCost_root_slice)

noncomputable section

private def parameterSlope (x q : ℝ) : ℝ :=
  -((8 - 2 * x) * (1 + q) / (2 * (1 - q ^ 2) ^ 2 * (1 - x - q ^ 2)))

private theorem signedCost_parameter_hasDeriv (α β x q δ : ℝ) :
    HasDerivAt (fun t => signedCost α β (t, (x, q))) (parameterSlope x q) δ := by
  let v := 1 - q ^ 2
  let A := AnchoredSampling.WeightedTransitionQuadratic.scaleOneInnerCost α β x
  let S : ℝ := (1 + q) / (2 * v ^ 2)
  let K : ℝ := 1 - x - q ^ 2
  have h := ((((hasDerivAt_id δ).mul_const S).const_sub (A + α / (4 * v))).div_const K
    ).const_mul (8 - 2 * x)
  convert h.sub_const (2 * A) using 1
  · rfl
  · simp only [parameterSlope, v, S, K, one_mul, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem fixed_design_parameter_hasDeriv {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ < α) {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    HasDerivAt (fun t => weightedCost α β (α - t) 1 z.1 z.2)
      (parameterSlope z.1 (Real.sqrt (1 - z.2))) δ := by
  let q := Real.sqrt (1 - z.2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : 1 - q ^ 2 = z.2 := by
    have hv : z.2 ≤ 1 := hz.2.2
    rw [show q ^ 2 = 1 - z.2 from Real.sq_sqrt (sub_nonneg.mpr hv)]
    ring
  exact (signedCost_parameter_hasDeriv α β z.1 q δ).congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds hδ] with t ht
    have hgap : z.1 < 1 - q ^ 2 := hq₂.symm ▸ hz.2.1
    have he : weightedCost α β (α - t) 1 z.1 (1 - q ^ 2) = signedCost α β (t, (z.1, q)) :=
      weightedCost_root_slice hα hβ (show t ≤ α from ht.le) hz.1 hq hgap
    rw [hq₂] at he
    exact he)

private theorem attained_cost_derivative {α β δ d : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ < α)
    {opt : ℝ → ℝ × ℝ}
    (hopt : ∀ t ≤ α, opt t ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - t) 1 z.1 z.2) legalRatios (opt t))
    (hd : HasDerivAt (fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2) d δ) :
    d = parameterSlope (opt δ).1 (Real.sqrt (1 - (opt δ).2)) := by
  let f := fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2
  let g := fun t => weightedCost α β (α - t) 1 (opt δ).1 (opt δ).2
  have hlegal := (hopt δ hδ.le).1
  have hmin : IsLocalMin (fun t => g t - f t) δ := by
    filter_upwards [Iio_mem_nhds hδ] with t ht
    have hle : f t ≤ g t := (hopt t (show t ≤ α from ht.le)).2 hlegal
    have heq : f δ = g δ := rfl
    simpa only [heq, sub_self] using sub_nonneg.mpr hle
  have hzero := hmin.deriv_eq_zero
  rw [((fixed_design_parameter_hasDeriv hα hβ hδ hlegal).fun_sub hd).deriv] at hzero
  exact (sub_eq_zero.mp hzero).symm

open AnchoredSamplingWeightedOuter (weighted_outer_endpoint_criterion)
open AnchoredSampling.WeightedTransitionQuadratic (weighted_optimal_right_parameters)

private theorem physical_value_branches {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {opt : ℝ → ℝ × ℝ}
    (hopt : ∀ t ≤ α, opt t ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - t) 1 z.1 z.2) legalRatios (opt t))
    {X Y Q : ℝ → ℝ}
    (hX₀ : X 0 = (opt 0).1) (hY₀ : Y 0 = (opt 0).1) (hQ₀ : Q 0 = 0)
    (hYL : (fun t => (opt t).1) =ᶠ[𝓝[<] (0 : ℝ)] Y)
    (hP : (fun t => (X t, Q t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => ((opt t).1, Real.sqrt (1 - (opt t).2))) :
    let m := fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2
    let L := fun t => signedCost α β (t, (Y t, 0))
    let R := fun t => signedCost α β (t, (X t, Q t))
    m =ᶠ[𝓝[<] (0 : ℝ)] L ∧ m =ᶠ[𝓝[>] (0 : ℝ)] R ∧ m 0 = L 0 ∧ m 0 = R 0 := by
  have hend (t : ℝ) (ht : t ≤ 0) : (opt t).2 = 1 := by
    have htol : α ≤ α - t := by linarith
    exact (weighted_outer_endpoint_criterion hα.le hβ (hα.le.trans htol)).2.1.mpr htol
      1 ⟨zero_lt_one, le_rfl⟩ (opt t) (hopt t (ht.trans hα.le))
  have hcost (t : ℝ) (ht : t ≤ α) :
      weightedCost α β (α - t) 1 (opt t).1 (opt t).2 =
      signedCost α β (t, ((opt t).1, Real.sqrt (1 - (opt t).2))) := by
    have hz := (hopt t ht).1
    let q := Real.sqrt (1 - (opt t).2)
    have hq : 1 - q ^ 2 = (opt t).2 := by
      rw [show q ^ 2 = 1 - (opt t).2 from Real.sq_sqrt (sub_nonneg.mpr hz.2.2)]
      ring
    have he : weightedCost α β (α - t) 1 (opt t).1 (1 - q ^ 2) =
        signedCost α β (t, ((opt t).1, q)) :=
      weightedCost_root_slice hα.le hβ.le ht hz.1 (Real.sqrt_nonneg _) (hq.symm ▸ hz.2.1)
    rwa [hq] at he
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hYL, self_mem_nhdsWithin] with t hy ht
    have ht' : t < 0 := ht
    simpa [hend t ht'.le, hy] using hcost t (ht'.le.trans hα.le)
  · filter_upwards [hP, weighted_optimal_right_parameters hα] with t hp ht
    exact (hcost t ht.2).trans (congrArg (fun z => signedCost α β (t,z)) hp.symm)
  · simpa [hY₀, hend 0 le_rfl] using hcost 0 hα.le
  · simpa [hX₀, hQ₀, hend 0 le_rfl] using hcost 0 hα.le

private theorem physical_cost_deriv_matches_root {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {opt : ℝ → ℝ × ℝ}
    (hopt : ∀ t ≤ α, opt t ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - t) 1 z.1 z.2) legalRatios (opt t))
    {s : Set ℝ} (hs : IsOpen s) {X Q L : ℝ → ℝ}
    (hL : ContDiffAt ℝ 1 L 0)
    (he : (fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2) =ᶠ[𝓝[s] (0 : ℝ)] L)
    (hRoot : (fun t => (X t, Q t)) =ᶠ[𝓝[s] (0 : ℝ)]
      fun t => ((opt t).1, Real.sqrt (1 - (opt t).2))) :
    deriv L =ᶠ[𝓝[s] (0 : ℝ)] fun t => parameterSlope (X t) (Q t) := by
  have ht : ∀ᶠ t in 𝓝[s] (0 : ℝ), t < α :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), t < α from Iio_mem_nhds hα).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [ht, hRoot,
    (hL.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    AnchoredSampling.WeightedTransitionInnerThreshold.eventually_local_eq_on_side hs he]
    with t ht hr hd hf
  have hd' := hd.differentiableAt_one.hasDerivAt.congr_of_eventuallyEq hf
  have h := attained_cost_derivative hα.le hβ.le ht hopt hd'
  exact h.trans (congrArg (fun z => parameterSlope z.1 z.2) hr.symm)


private theorem parameter_slope_at_zero {X Q : ℝ → ℝ} {x a b : ℝ}
    (hX : HasDerivAt X a 0) (hQ : HasDerivAt Q b 0)
    (hX₀ : X 0 = x) (hQ₀ : Q 0 = 0) (hx : x < 1) :
    HasDerivAt (fun δ => -((8 - 2 * X δ) * (1 + Q δ) /
      (2 * (1 - Q δ ^ 2) ^ 2 * (1 - X δ - Q δ ^ 2))))
      (-(3 * a / (1 - x) ^ 2) - (4 - x) * b / (1 - x)) 0 := by
  have hnum := ((hX.const_mul 2).const_sub 8).fun_mul (hQ.const_add 1)
  have hq2 := hQ.fun_pow 2
  have hv := hq2.const_sub 1
  have hg := (hX.const_sub 1).fun_sub hq2
  have hd := ((hv.fun_pow 2).const_mul 2).fun_mul hg
  have hne : 2 * (1 - Q 0 ^ 2) ^ 2 * (1 - X 0 - Q 0 ^ 2) ≠ 0 := by
    simpa [hX₀, hQ₀] using (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (sub_pos.mpr hx).ne')
  convert (hnum.fun_div hd hne).neg using 1
  simp [hX₀, hQ₀]
  field_simp [(sub_pos.mpr hx).ne']
  ring

open AnchoredSampling.WeightedTransitionInnerThreshold
  (left_branch weighted_inner_threshold_contDiff contDiffAt_one_of_sides
    eventually_local_eq_on_side)
open AnchoredSampling.WeightedTransitionOuterRegularity
  (analytic_root_hasDeriv distinct_one_sided_derivatives)
open AnchoredSampling.WeightedTransitionAnalytic
  (signedCost_analytic weighted_optimizer_root_analytic)
open AnchoredSampling.WeightedTransitionQuadratic (weighted_outer_quadratic_gap scaleOneInnerCost)

private theorem globally_minimizing_value_curvature {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ)
    (hopt : ∀ t ≤ α, opt t ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - t) 1 z.1 z.2) legalRatios (opt t)) :
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let D := 4 * A + α * (2 - x)
    let H := deriv (deriv (fun y => weightedCost α β (α - 0) 1 y 1)) x
    let left := -(9 / ((1 - x) ^ 4 * H))
    let right := left - (4 - x) / D
    let m := fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2
    ContDiffAt ℝ 1 m 0 ∧ HasDerivAt m (-(4 - x) / (1 - x)) 0 ∧
      HasDerivWithinAt (deriv m) left (Iio 0) 0 ∧
      HasDerivWithinAt (deriv m) right (Ioi 0) 0 ∧
      right < left ∧ left < 0 ∧ ¬ DifferentiableAt ℝ (deriv m) 0 := by
  dsimp only
  let x := (opt 0).1
  let inner := fun t => (opt t).1
  let m := fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := (1 - x) / D
  let a := deriv inner 0
  let H := deriv (deriv (fun y => weightedCost α β (α - 0) 1 y 1)) x
  have hm := (hopt 0 hα.le).1
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, hm.2.1.trans_le hm.2.2⟩
  have hf := fun t (ht : t ∈ Icc (0 : ℝ) α) => hopt t ht.2
  obtain ⟨Y, hY₀, hY, hYL, _⟩ := left_branch hα hβ opt hopt
  obtain ⟨P, hP, hP₀, hPR⟩ := weighted_optimizer_root_analytic hα hβ opt hf
  let X := fun t => (P t).1
  let Q := fun t => (P t).2
  let Z := fun _ : ℝ => (0 : ℝ)
  have hX₀ : X 0 = x := by
    change (P 0).1 = x
    rw [hP₀]
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hX : ContDiffAt ℝ ω X 0 := contDiffAt_fst.comp 0 hP.contDiffAt
  have hQ : ContDiffAt ℝ ω Q 0 := contDiffAt_snd.comp 0 hP.contDiffAt
  have hXR : inner =ᶠ[𝓝[>] (0 : ℝ)] X :=
    hPR.mono fun _ h => (congrArg Prod.fst h).symm
  have hQR : Q =ᶠ[𝓝[>] (0 : ℝ)] fun t => Real.sqrt (1 - (opt t).2) :=
    hPR.mono fun _ h => congrArg Prod.snd h
  have hZL : (fun t => (Y t, Z t)) =ᶠ[𝓝[<] (0 : ℝ)] fun t =>
      ((opt t).1, Real.sqrt (1 - (opt t).2)) := by
    filter_upwards [hYL, self_mem_nhdsWithin] with t ht hside
    have hn : t ≤ 0 := le_of_lt hside
    have htol : α ≤ α - t := by linarith
    have hv := (weighted_outer_endpoint_criterion hα.le hβ (hα.le.trans htol)).2.1.mpr htol
      1 ⟨zero_lt_one, le_rfl⟩ (opt t) (hopt t (hn.trans hα.le))
    simp [ht, hv, Z]
  obtain ⟨hC, hQlim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hf
  have hQ' := analytic_root_hasDeriv (C := C) (hQ.differentiableAt (by simp)) hQ₀ hQR hQlim
  obtain ⟨_, hInner, hInnerPos⟩ := weighted_inner_threshold_contDiff hα hβ opt hopt
  have hY' : HasDerivAt Y a 0 := by
    have dY := (hY.differentiableAt (by simp)).hasDerivAt
    have h := dY.hasDerivWithinAt.congr_of_eventuallyEq hYL hY₀.symm
    have ha := (h.derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
      (hInner.differentiableAt.derivWithin (uniqueDiffWithinAt_Iio _))
    change deriv Y 0 = a at ha
    rwa [← ha]
  have hX' : HasDerivAt X a 0 := by
    have dX := (hX.differentiableAt (by simp)).hasDerivAt
    have h := dX.hasDerivWithinAt.congr_of_eventuallyEq hXR hX₀.symm
    have ha := (h.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
      (hInner.differentiableAt.derivWithin (uniqueDiffWithinAt_Ioi _))
    change deriv X 0 = a at ha
    rwa [← ha]
  let L := fun t => signedCost α β (t, (Y t, 0))
  let R := fun t => signedCost α β (t, (X t, Q t))
  let pL := fun t => parameterSlope (Y t) 0
  let pR := fun t => parameterSlope (X t) (Q t)
  obtain ⟨heL, heR, hL₀, hR₀⟩ := physical_value_branches hα hβ hopt hX₀ hY₀ hQ₀ hYL
    (show (fun t => (X t, Q t)) =ᶠ[𝓝[>] (0 : ℝ)] _ from hPR.mono (fun _ h => by
      simpa [X, Q] using h))
  have analyticBranch {U S : ℝ → ℝ} (hU : ContDiffAt ℝ ω U 0) (hS : ContDiffAt ℝ ω S 0)
      (hU₀ : U 0 = x) (hS₀ : S 0 = 0) :
      ContDiffAt ℝ ω (fun t => signedCost α β (t, (U t, S t))) 0 := by
    let v := fun t : ℝ => (t, (U t, S t))
    have hv : ContDiffAt ℝ ω v 0 := contDiffAt_id.prodMk (hU.prodMk hS)
    have hc : ContDiffAt ℝ ω (signedCost α β) (v 0) := by
      change ContDiffAt ℝ ω (signedCost α β) (0, (U 0, S 0))
      rw [hU₀, hS₀]
      exact signedCost_analytic (p := (0, (x, 0))) hx.1 hx.2 (by simpa using hx.2)
    exact hc.comp 0 hv
  have hL : ContDiffAt ℝ ω L 0 := analyticBranch hY contDiffAt_const hY₀ rfl
  have hR : ContDiffAt ℝ ω R 0 := analyticBranch hX hQ hX₀ hQ₀
  have h₁ : (1 : ℕ∞ω) ≤ ω := le_top
  have h₂ : (2 : ℕ∞ω) ≤ ω := le_top
  have hpL := physical_cost_deriv_matches_root hα hβ hopt isOpen_Iio (hL.of_le h₁) heL hZL
  have hpR := physical_cost_deriv_matches_root hα hβ hopt isOpen_Ioi (hR.of_le h₁) heR
    (show (fun t => (X t, Q t)) =ᶠ[𝓝[>] (0 : ℝ)] _ from hPR.mono (fun _ h => by
      simpa [X, Q] using h))
  have hpLd : HasDerivAt pL (-(3 * a / (1 - x) ^ 2)) 0 := by
    simpa [pL, parameterSlope] using parameter_slope_at_zero hY' (hasDerivAt_const 0 (0 : ℝ))
      hY₀ rfl hx.2
  have hpRd : HasDerivAt pR (-(3 * a / (1 - x) ^ 2) - (4 - x) * C / (1 - x)) 0 :=
    parameter_slope_at_zero hX' hQ' hX₀ hQ₀ hx.2
  have hpL₀ : pL 0 = -(4 - x) / (1 - x) := by
    change parameterSlope (Y 0) 0 = _
    rw [show Y 0 = x from hY₀]
    simp only [parameterSlope, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, add_zero, mul_one]
    field_simp [(sub_pos.mpr hx.2).ne']
    ring
  have hpR₀ : pR 0 = pL 0 := by simp [pR, pL, hQ₀, hX₀, hY₀, x]
  have hdLcont : ContinuousAt (deriv L) 0 :=
    ((hL.of_le h₂).derivWithin (m := 1) (by norm_num)).continuousAt
  have hdRcont : ContinuousAt (deriv R) 0 :=
    ((hR.of_le h₂).derivWithin (m := 1) (by norm_num)).continuousAt
  have hdL₀ : deriv L 0 = pL 0 := tendsto_nhds_unique hdLcont.continuousWithinAt
    (hpLd.continuousAt.continuousWithinAt.congr' hpL.symm)
  have hdR₀ : deriv R 0 = pR 0 := tendsto_nhds_unique hdRcont.continuousWithinAt
    (hpRd.continuousAt.continuousWithinAt.congr' hpR.symm)
  obtain ⟨hMC, hMd⟩ := contDiffAt_one_of_sides heL heR hL₀ hR₀
    (hL.of_le h₁) (hR.of_le h₁) (hdL₀.trans (hpR₀.symm.trans hdR₀.symm))
  have hMpL : deriv m 0 = pL 0 := hMd.deriv.trans hdL₀
  have hMpR : deriv m 0 = pR 0 := hMpL.trans hpR₀.symm
  have hEqL : deriv m =ᶠ[𝓝[<] (0 : ℝ)] pL :=
    Filter.EventuallyEq.trans
      ((eventually_local_eq_on_side isOpen_Iio heL).mono fun _ he => he.deriv_eq) hpL
  have hEqR : deriv m =ᶠ[𝓝[>] (0 : ℝ)] pR :=
    Filter.EventuallyEq.trans
      ((eventually_local_eq_on_side isOpen_Ioi heR).mono fun _ he => he.deriv_eq) hpR
  have hD : 0 < D := by
    have hpos : 0 < C := hC
    have hs := sub_pos.mpr hx.2
    rcases (div_pos_iff.mp hpos) with h | h
    · exact h.2
    · exact False.elim (not_lt_of_ge hs.le h.1)
  have hCD : (4 - x) * C / (1 - x) = (4 - x) / D := by
    dsimp [C]
    field_simp [hD.ne', (sub_pos.mpr hx.2).ne']
  have hML := hpLd.hasDerivWithinAt.congr_of_eventuallyEq hEqL hMpL
  have hMR := hpRd.hasDerivWithinAt.congr_of_eventuallyEq hEqR hMpR
  rw [hCD] at hMR
  have hleft : -(3 * a / (1 - x) ^ 2) = -(9 / ((1 - x) ^ 4 * H)) := by
    have ha : a = 3 / (1 - x) ^ 2 / H := by
      simpa only [H, sub_zero] using hInner.deriv
    have hH : H ≠ 0 := by
      intro h
      have hap : 0 < a := hInnerPos
      rw [ha, h, div_zero] at hap
      exact (lt_irrefl 0) hap
    rw [ha]
    field_simp [(sub_pos.mpr hx.2).ne', hH]
    ring
  have hleftNeg : -(3 * a / (1 - x) ^ 2) < 0 :=
    neg_neg_of_pos (div_pos (mul_pos (by norm_num) hInnerPos) (pow_pos (sub_pos.mpr hx.2) 2))
  rw [hleft] at hML hMR hleftNeg
  have hpos : 0 < (4 - x) / D := div_pos (by linarith [hx.2]) hD
  have hrightLt : -(9 / ((1 - x) ^ 4 * H)) - (4 - x) / D < -(9 / ((1 - x) ^ 4 * H)) :=
    sub_lt_self _ hpos
  exact ⟨hMC, (hdL₀.trans hpL₀) ▸ hMd, hML, hMR,
    hrightLt, hleftNeg, distinct_one_sided_derivatives hML hMR hrightLt.ne.symm⟩

/-- The actual scale-one cost has matching first derivatives and distinct one-sided second
derivatives at equal anchor and outer tolerances, for any locally optimal selection. -/
theorem weighted_attained_value_curvature {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (opt : ℝ → ℝ × ℝ)
    (hopt : ∀ δ ∈ Ioo (-ε) ε, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let D := 4 * A + α * (2 - x)
    let H := deriv (deriv (fun y => weightedCost α β (α - 0) 1 y 1)) x
    let left := -(9 / ((1 - x) ^ 4 * H))
    let right := left - (4 - x) / D
    let m := fun t => weightedCost α β (α - t) 1 (opt t).1 (opt t).2
    ContDiffAt ℝ 1 m 0 ∧ HasDerivAt m (-(4 - x) / (1 - x)) 0 ∧
      HasDerivWithinAt (deriv m) left (Iio 0) 0 ∧
      HasDerivWithinAt (deriv m) right (Ioi 0) 0 ∧
      right < left ∧ left < 0 ∧ ¬ DifferentiableAt ℝ (deriv m) 0 := by
  classical
  dsimp only
  let design (δ : ℝ) (z : ℝ × ℝ) : Prop :=
    z ∈ legalRatios ∧ IsMinOn (fun p : ℝ × ℝ =>
      weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z
  have hExist (δ : ℝ) : ∃ z, design (min δ α) z :=
    (weighted_outer_endpoint_criterion hα.le hβ
      (sub_nonneg.mpr (min_le_right δ α))).1 1 ⟨zero_lt_one, le_rfl⟩
  choose fallback hFallback using hExist
  let extended := fun δ => if δ ∈ Ioo (-ε) ε then opt δ else fallback δ
  have hExtended (δ : ℝ) (hδ : δ ≤ α) : design δ (extended δ) := by
    by_cases h : δ ∈ Ioo (-ε) ε
    · simpa only [extended, ite_eq_left h] using hopt δ h
    · simpa only [extended, ite_eq_right h, min_eq_left hδ] using hFallback δ
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hAgree : opt =ᶠ[𝓝 (0 : ℝ)] extended := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with δ hδ
    exact (show extended δ = opt δ from ite_eq_left hδ).symm
  have hBase := congrArg Prod.fst hAgree.eq_of_nhds
  let m := fun δ => weightedCost α β (α - δ) 1 (opt δ).1 (opt δ).2
  let mExt := fun δ => weightedCost α β (α - δ) 1 (extended δ).1 (extended δ).2
  have hValue : m =ᶠ[𝓝 (0 : ℝ)] mExt := hAgree.mono fun δ h => by simp [m, mExt, h]
  have hDeriv : deriv m =ᶠ[𝓝 (0 : ℝ)] deriv mExt := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with δ hδ
    have he : m =ᶠ[𝓝 δ] mExt := by
      filter_upwards [isOpen_Ioo.mem_nhds hδ] with t ht
      simp only [m, mExt, extended, ite_eq_left ht]
    exact he.deriv_eq
  obtain ⟨hC, hFirst, hL, hR, hOrder, hNeg, hN⟩ :=
    globally_minimizing_value_curvature hα hβ extended hExtended
  change ContDiffAt ℝ 1 mExt 0 at hC
  refine ⟨hC.congr_of_eventuallyEq hValue, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← hBase] using hFirst.congr_of_eventuallyEq hValue
  · simpa only [← hBase] using
      hL.congr_of_eventuallyEq (hDeriv.filter_mono nhdsWithin_le_nhds) hDeriv.eq_of_nhds
  · simpa only [← hBase] using
      hR.congr_of_eventuallyEq (hDeriv.filter_mono nhdsWithin_le_nhds) hDeriv.eq_of_nhds
  · simpa only [← hBase] using hOrder
  · simpa only [← hBase] using hNeg
  · exact fun hd => hN (hd.congr_of_eventuallyEq hDeriv.symm)

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
