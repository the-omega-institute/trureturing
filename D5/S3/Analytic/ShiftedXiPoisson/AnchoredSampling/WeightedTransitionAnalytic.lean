/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitContDiff]
   utility: none
   digest: The weighted scale-one optimum has a local analytic branch in the signed outer root. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic continuation at the weighted endpoint

The inner curvature and the outer stationary slope give an invertible derivative
in the signed outer-root coordinates at the baseline optimum.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic

open Filter Set
open scoped Topology ContDiff
open AnchoredSamplingStability (triplePositiveFactor)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter
  (weightedCost weightedCost_eq_scalar weighted_outer_endpoint_criterion)
open AnchoredSamplingOptimizerPaths (scalar_map_invertible)
open WeightedTransitionQuadratic
  (weighted_optimal_right_parameters weighted_optimizer_tendsto scaleOneInnerCost
    scaleOneInnerCost_pos weightedCost_root_slice weighted_outer_root_stationary)

private def reciprocalTerm (a p x : ℝ) : ℝ :=
  x ^ (-a) * (1 - x) ^ (-p)

private def reciprocalLogSlope (a p x : ℝ) : ℝ :=
  -a / x + p / (1 - x)

private theorem reciprocalTerm_hasDeriv {a p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reciprocalTerm a p) (reciprocalTerm a p x * reciprocalLogSlope a p x) x := by
  have hx0 := hx.1.ne'
  have hs := (sub_pos.mpr hx.2).ne'
  have ha := (hasDerivAt_id x).rpow_const (p := -a) (Or.inl hx0)
  have hb := ((hasDerivAt_id x).const_sub 1).rpow_const (p := -p) (Or.inl hs)
  unfold reciprocalTerm reciprocalLogSlope
  convert ha.fun_mul hb using 1
  all_goals simp only [id_eq]
  rw [Real.rpow_sub_one hx0, Real.rpow_sub_one hs]
  field_simp [hx0, hs]

private theorem reciprocalLogSlope_hasDeriv {a p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reciprocalLogSlope a p) (a / x ^ 2 + p / (1 - x) ^ 2) x := by
  have hx0 := hx.1.ne'
  have hs := (sub_pos.mpr hx.2).ne'
  have ha := (hasDerivAt_const x (-a)).fun_div (hasDerivAt_id x) hx0
  have hb := (hasDerivAt_const x p).fun_div ((hasDerivAt_id x).const_sub 1) hs
  unfold reciprocalLogSlope
  convert ha.fun_add hb using 1
  all_goals simp only [id_eq]
  ring

private theorem reciprocalTerm_deriv2_pos {a p x : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hap : 0 < a + p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (reciprocalTerm a p)) x := by
  have he : deriv (reciprocalTerm a p) =ᶠ[𝓝 x]
      fun y => reciprocalTerm a p y * reciprocalLogSlope a p y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (reciprocalTerm_hasDeriv (a := a) (p := p) hy).deriv
  rw [(((reciprocalTerm_hasDeriv (a := a) (p := p) hx).mul
    (reciprocalLogSlope_hasDeriv (a := a) (p := p) hx)).congr_of_eventuallyEq he).deriv]
  have hpw : 0 < reciprocalTerm a p x := by
    unfold reciprocalTerm
    exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  have hpos : 0 < a / x ^ 2 + p / (1 - x) ^ 2 := by
    have hx0 := hx.1
    have hy0 := sub_pos.mpr hx.2
    by_cases ha' : 0 < a
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · have hp' : 0 < p := by linarith [le_of_not_gt ha']
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hsum : 0 < reciprocalLogSlope a p x ^ 2 + (a / x ^ 2 + p / (1 - x) ^ 2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hpos
  convert mul_pos hpw hsum using 1
  ring

private def baselineExpansion (α β x : ℝ) : ℝ :=
  α / 2 + (3 * α / 2) * reciprocalTerm 0 1 x +
    (3 * α / 2) * reciprocalTerm 2 0 x +
    (3 * (α + β)) * reciprocalTerm 2 (1 / 2) x +
    (3 * α / 2 + 3 * β) * reciprocalTerm 2 1 x

private theorem baselineCost_eq_expansion {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    weightedCost α β α 1 x 1 = baselineExpansion α β x := by
  have hx₀ := hx.1
  have hs := sub_pos.mpr hx.2
  have hroot : 0 < √(1 - x) := Real.sqrt_pos.2 hs
  rw [weightedCost_eq_scalar hα hβ hα ⟨zero_lt_one, le_rfl⟩ hx.1 hx.2 le_rfl]
  change ((8 - 2 * (1 * 1)) *
      ((α + β) * triplePositiveFactor 1 x - α * 1 / (4 * x)) +
    (8 - 2 * (1 * x)) * ((α - α) * triplePositiveFactor 1 1 + α * 1 / (4 * 1))) /
      (1 - x) = _
  unfold baselineExpansion reciprocalTerm triplePositiveFactor
  simp only [one_mul, mul_one, sub_self, zero_mul, zero_add, neg_zero, Real.rpow_zero,
    Real.rpow_neg_one]
  rw [show x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ by
    rw [Real.rpow_neg hx₀.le]
    exact congrArg Inv.inv (Real.rpow_natCast x 2)]
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  rw [← Real.sq_sqrt hs.le]
  field_simp [hx₀.ne', hroot.ne']
  have hx_eq : x = 1 - (√(1 - x)) ^ 2 := by linarith [Real.sq_sqrt hs.le]
  generalize √(1 - x) = q at *
  rw [hx_eq, Real.sqrt_sq hroot.le]
  ring

private theorem baselineCost_deriv2_pos {α β x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (fun y => weightedCost α β α 1 y 1)) x := by
  let g := fun y => weightedCost α β α 1 y 1
  let u := fun y => (3 * α / 2) * deriv (reciprocalTerm 0 1) y +
    (3 * α / 2) * deriv (reciprocalTerm 2 0) y +
    (3 * (α + β)) * deriv (reciprocalTerm 2 (1 / 2)) y +
    (3 * α / 2 + 3 * β) * deriv (reciprocalTerm 2 1) y
  have hfirst : deriv g =ᶠ[𝓝 x] u := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have ht (a p : ℝ) : HasDerivAt (reciprocalTerm a p)
        (deriv (reciprocalTerm a p) y) y :=
      (reciprocalTerm_hasDeriv hy).differentiableAt.hasDerivAt
    have hd := ((((ht 0 1).const_mul (3 * α / 2)).const_add (α / 2)).add
      ((ht 2 0).const_mul (3 * α / 2))).add
      ((ht 2 (1 / 2)).const_mul (3 * (α + β))) |>.add
      ((ht 2 1).const_mul (3 * α / 2 + 3 * β))
    have hg : g =ᶠ[𝓝 y] baselineExpansion α β := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact baselineCost_eq_expansion hα.le hβ.le hz
    exact (show HasDerivAt (baselineExpansion α β) (u y) y from hd)
      |>.congr_of_eventuallyEq hg |>.deriv
  have h01 := reciprocalTerm_deriv2_pos (a := 0) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h20 := reciprocalTerm_deriv2_pos (a := 2) (p := 0)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h2h := reciprocalTerm_deriv2_pos (a := 2) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h21 := reciprocalTerm_deriv2_pos (a := 2) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) hx
  have hd1 := (differentiableAt_of_deriv_ne_zero h01.ne').hasDerivAt.const_mul (3 * α / 2)
  have hd2 := (differentiableAt_of_deriv_ne_zero h20.ne').hasDerivAt.const_mul (3 * α / 2)
  have hd3 := (differentiableAt_of_deriv_ne_zero h2h.ne').hasDerivAt.const_mul (3 * (α + β))
  have hd4 := (differentiableAt_of_deriv_ne_zero h21.ne').hasDerivAt.const_mul (3 * α / 2 + 3 * β)
  change 0 < deriv (deriv g) x
  rw [(((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq hfirst |>.deriv]
  positivity

private theorem analytic_product_branch {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {x a b : ℝ}
    (hF : ContDiffAt ℝ ω F (0, (x, 0)))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : HasDerivAt (fun y : ℝ => F (0, (y, 0))) (a, 0) x)
    (hq : HasDerivAt (fun q : ℝ => F (0, (x, q))) (0, b) 0)
    {opt : ℝ → ℝ × ℝ}
    (ht : Tendsto opt (𝓝[>] (0 : ℝ)) (𝓝 (x, 0)))
    (hz : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), F (δ, opt δ) = F (0, (x, 0))) :
    ∃ branch : ℝ → ℝ × ℝ, branch 0 = (x, 0) ∧ AnalyticAt ℝ branch 0 ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] opt := by
  let L := fderiv ℝ F (0, (x, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have dF := (hF.differentiableAt (by simp)).hasFDerivAt
  have dL : HasFDerivAt (fun z => F (0, z)) L (x, 0) :=
    dF.comp (x, 0) (hasFDerivAt_prodMk_right 0 (x, 0))
  have he1 : L (1, 0) = (a, 0) := by
    have hd := (dL.comp x (hasFDerivAt_prodMk_left x (0 : ℝ))).hasDerivAt
    exact hd.deriv.symm.trans hx.deriv
  have he2 : L (0, 1) = (0, b) := by
    have hd := (dL.comp (0 : ℝ) (hasFDerivAt_prodMk_right x (0 : ℝ))).hasDerivAt
    exact hd.deriv.symm.trans hq.deriv
  let A := ContinuousLinearMap.toSpanSingleton ℝ a
  let B := ContinuousLinearMap.toSpanSingleton ℝ b
  obtain ⟨eA, heA⟩ := scalar_map_invertible (L := A) (by simpa [A] using ha)
  obtain ⟨eB, heB⟩ := scalar_map_invertible (L := B) (by simpa [B] using hb)
  have he : (eA.prodCongr eB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearEquiv.coe_prodCongr, heA, heB]
    have hz' : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hL := congrArg L hz'
    rw [map_add, map_smul, map_smul, he1, he2] at hL
    simpa [A, B, Prod.map, ContinuousLinearMap.toSpanSingleton_apply] using hL.symm
  have hi : L.IsInvertible := ⟨eA.prodCongr eB, he⟩
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hF.implicitFunction hn hi, hF.implicitFunction_apply_self hn hi,
    (hF.contDiffAt_implicitFunction hn hi).analyticAt, ?_⟩
  have hd : Tendsto (fun δ : ℝ => (δ, opt δ)) (𝓝[>] (0 : ℝ)) (𝓝 (0, (x, 0))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht
  have hm := hd.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi)
  filter_upwards [hm, hz] with δ hδ hδz
  exact hδ.mp hδz


private abbrev Param := ℝ × (ℝ × ℝ)

private def signedCost (α β : ℝ) (p : Param) : ℝ :=
  let δ := p.1
  let x := p.2.1
  let q := p.2.2
  let v := 1 - q ^ 2
  let A := scaleOneInnerCost α β x
  (8 - 2 * x) * ((A + α / (4 * v) - δ * ((1 + q) / (2 * v ^ 2))) /
    (1 - x - q ^ 2)) - 2 * A

private def innerEquation (α β : ℝ) (p : Param) : ℝ :=
  deriv (fun x => signedCost α β (p.1, (x, p.2.2))) p.2.1

private def outerDenom (α β x q : ℝ) : ℝ :=
  α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
    2 * (scaleOneInnerCost α β x + α / (4 * (1 - q ^ 2)))

private def outerNumer (x q : ℝ) : ℝ :=
  (1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
    2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))

private def stationary (α β : ℝ) (p : Param) : ℝ × ℝ :=
  (innerEquation α β p, p.2.2 * outerDenom α β p.2.1 p.2.2 - p.1 * outerNumer p.2.1 p.2.2)

private theorem signedCost_eq_weighted {α β δ x q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ ≤ α)
    (hx : 0 < x) (hq : 0 ≤ q) (hgap : x < 1 - q ^ 2) :
    signedCost α β (δ, (x, q)) = weightedCost α β (α - δ) 1 x (1 - q ^ 2) := by
  exact (weightedCost_root_slice hα hβ hδ hx hq hgap).symm

private theorem signedCost_analytic {α β : ℝ} {p : Param}
    (hx : 0 < p.2.1) (hx₁ : p.2.1 < 1) (hgap : p.2.1 < 1 - p.2.2 ^ 2) :
    ContDiffAt ℝ ω (signedCost α β) p := by
  have hv := (hx.trans hgap).ne'
  have hg : 1 - p.2.1 - p.2.2 ^ 2 ≠ 0 := by linarith
  have hs : ContDiffAt ℝ ω (fun z : Param => √(1 - z.2.1)) p :=
    (Real.contDiffAt_sqrt (sub_pos.mpr hx₁).ne').comp p (by fun_prop)
  unfold signedCost scaleOneInnerCost triplePositiveFactor
  simp only [one_mul]
  fun_prop (disch := first | exact hg | positivity | exact fun h => hv h)

private theorem innerEquation_analytic {α β : ℝ} {p : Param}
    (hx : 0 < p.2.1) (hx₁ : p.2.1 < 1) (hgap : p.2.1 < 1 - p.2.2 ^ 2) :
    ContDiffAt ℝ ω (innerEquation α β) p := by
  let f : Param → ℝ → ℝ := fun z x => signedCost α β (z.1, (x, z.2.2))
  let g : Param → ℝ := fun z => z.2.1
  let R : Param × ℝ → Param := fun z => (z.1.1, (z.2, z.1.2.2))
  have hc : ContDiffAt ℝ ω (Function.uncurry f) (p, g p) := by
    change ContDiffAt ℝ ω (signedCost α β ∘ R) (p, g p)
    exact (signedCost_analytic (p := p) hx hx₁ hgap).comp (p, g p)
      (show ContDiffAt ℝ ω R (p, g p) by dsimp only [R]; fun_prop)
  exact (hc.fderiv (show ContDiffAt ℝ ω g p by dsimp only [g]; fun_prop) (by simp)).clm_apply
    (g := fun _ => (1 : ℝ)) contDiffAt_const

private theorem stationary_analytic {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ω (stationary α β) (0, (x, 0)) := by
  have hgap : x < 1 - (0 : ℝ) ^ 2 := by simpa using hx.2
  have harg : ContDiffAt ℝ ω (fun p : Param => 1 - p.2.1) (0, (x, 0)) := by fun_prop
  have hs : ContDiffAt ℝ ω (fun p : Param => √(1 - p.2.1)) (0, (x, 0)) :=
    (Real.contDiffAt_sqrt (n := ω) (sub_pos.mpr hx.2).ne').comp (0, (x, 0)) harg
  apply (innerEquation_analytic hx.1 hx.2 hgap).prodMk
  have hx0 := hx.1
  have hr := (sub_pos.mpr hx.2).ne'
  unfold outerDenom outerNumer scaleOneInnerCost triplePositiveFactor
  simp only [one_mul]
  fun_prop (disch := first | exact hr | positivity | norm_num)

private theorem signedCost_zero_even (α β x : ℝ) :
    Function.Even (fun q : ℝ => signedCost α β (0, (x, q))) := by
  intro q
  simp [signedCost]

private theorem innerEquation_zero_even (α β x : ℝ) :
    Function.Even (fun q : ℝ => innerEquation α β (0, (x, q))) := by
  intro q
  unfold innerEquation
  apply congrArg (fun f : ℝ → ℝ => deriv f x)
  funext y
  exact signedCost_zero_even α β y q

private theorem even_deriv_zero {f : ℝ → ℝ} (he : Function.Even f) :
    deriv f 0 = 0 := by
  have hf : (fun q => f (-q)) = f := funext he
  have h := deriv_comp_neg (f := f) (x := 0)
  rw [hf, neg_zero] at h
  linarith

private theorem innerEquation_baseline {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    innerEquation α β (0, (x, 0)) = deriv (fun y => weightedCost α β α 1 y 1) x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simpa using signedCost_eq_weighted hα.le hβ.le hα.le hy.1 le_rfl (by simpa using hy.2)

private theorem stationary_inner_axis {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun y : ℝ => stationary α β (0, (y, 0))) (d, 0) x := by
  have hd := baselineCost_deriv2_pos hα hβ hx
  have hm : (fun y : ℝ => stationary α β (0, (y, 0))) =ᶠ[𝓝 x]
      (fun y => (deriv (fun z => weightedCost α β α 1 z 1) y, 0)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [stationary, innerEquation_baseline hα hβ hy]
  refine ⟨_, hd, ?_⟩
  exact ((differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt.prodMk
    (hasDerivAt_const x (0 : ℝ))).congr_of_eventuallyEq hm

private theorem stationary_outer_axis {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun q : ℝ => stationary α β (0, (x, q))) (0, d) 0 := by
  have hs := (innerEquation_analytic (α := α) (β := β) hx.1 hx.2
    (show x < 1 - (0 : ℝ)^2 by simpa using hx.2)).comp (0 : ℝ)
    (show ContDiffAt ℝ ω (fun q : ℝ => (0, (x, q))) 0 by fun_prop)
  have hds : DifferentiableAt ℝ (fun q : ℝ => innerEquation α β (0, (x, q))) 0 :=
    hs.differentiableAt (by simp)
  have hdx := hds.hasDerivAt
  rw [even_deriv_zero (innerEquation_zero_even α β x)] at hdx
  have hden : DifferentiableAt ℝ (outerDenom α β x) 0 := by
    unfold outerDenom
    fun_prop (disch := norm_num)
  have hd := (hasDerivAt_id (0 : ℝ)).fun_mul hden.hasDerivAt
  have hi := scaleOneInnerCost_pos hα.le hβ hx.1 hx.2
  have hpos : 0 < outerDenom α β x 0 := by
    have h1 := sub_pos.mpr hx.2
    unfold outerDenom
    norm_num
    positivity
  refine ⟨_, hpos, ?_⟩
  simpa [stationary] using hdx.prodMk hd

private theorem inner_minimizer_stationary {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : δ ≤ α) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun p : ℝ × ℝ => weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z) :
    innerEquation α β (δ, (z.1, √(1 - z.2))) = 0 := by
  let q := Real.sqrt (1 - z.2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqeq : 1 - q ^ 2 = z.2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hz.2.2), sub_sub_cancel]
  have hgap : z.1 < 1 - q ^ 2 := hqeq.symm ▸ hz.2.1
  have hleft := signedCost_eq_weighted hα.le hβ.le hδ hz.1 hq hgap
  rw [hqeq] at hleft
  have hmin : IsLocalMin (fun x => signedCost α β (δ, (x, q))) z.1 := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2.1] with x hx
    have hgap' : x < 1 - q ^ 2 := hqeq.symm ▸ hx.2
    have hright := signedCost_eq_weighted hα.le hβ.le hδ hx.1 hq hgap'
    rw [hqeq] at hright
    have hcost := hm (show (x, z.2) ∈ legalRatios from ⟨hx.1, hx.2, hz.2.2⟩)
    change weightedCost α β (α - δ) 1 z.1 z.2 ≤ weightedCost α β (α - δ) 1 x z.2 at hcost
    change signedCost α β (δ, (z.1, q)) ≤ signedCost α β (δ, (x, q))
    exact hleft.trans_le (hcost.trans_eq hright.symm)
  exact hmin.deriv_eq_zero

/-- Both optimal coordinates have a local analytic branch at the transition when
the outer depth is represented by the square root of its deficit. -/
theorem weighted_optimizer_root_analytic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    ∃ branch : ℝ → ℝ × ℝ, AnalyticAt ℝ branch 0 ∧ branch 0 = ((opt 0).1, 0) ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] fun δ => ((opt δ).1, Real.sqrt (1 - (opt δ).2)) := by
  let z₀ := opt 0
  let x₀ := z₀.1
  let S := fun δ => ((opt δ).1, √(1 - (opt δ).2))
  have hm₀ := hopt 0 ⟨le_rfl, hα.le⟩
  have hv₀ : z₀.2 = 1 := by
    have h := hm₀
    rw [sub_zero] at h
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ z₀ h
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hm₀.1.1, hm₀.1.2.1.trans_le hm₀.1.2.2⟩
  have hzero : stationary α β (0, (x₀, 0)) = 0 := by
    have hi := inner_minimizer_stationary hα hβ hα.le hm₀.1 hm₀.2
    change innerEquation α β (0, (x₀, √(1 - z₀.2))) = 0 at hi
    rw [hv₀, sub_self, Real.sqrt_zero] at hi
    simp [stationary, hi]
  have hactual : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), stationary α β (δ, S δ) = 0 := by
    filter_upwards [weighted_optimal_right_parameters hα] with δ hδ
    have hm := hopt δ ⟨hδ.1.le, hδ.2⟩
    have hi := inner_minimizer_stationary hα hβ hδ.2 hm.1 hm.2
    have ho := weighted_outer_root_stationary hα.le hβ hδ hm.1 hm.2
    exact Prod.ext hi (sub_eq_zero.mpr ho)
  have ht := weighted_optimizer_tendsto hα hβ hopt
  have hxT : Tendsto (fun δ => (opt δ).1) (𝓝[>] (0 : ℝ)) (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hvT : Tendsto (fun δ => (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 z₀.2) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hdT : Tendsto (fun δ => 1 - (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 (1 - z₀.2)) :=
    tendsto_const_nhds.sub hvT
  have hqT : Tendsto (fun δ => √(1 - (opt δ).2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hv₀, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdT
  obtain ⟨a, ha, hdx⟩ := stationary_inner_axis hα hβ hx₀
  obtain ⟨b, hb, hdq⟩ := stationary_outer_axis hα hβ hx₀
  obtain ⟨P, hp₀, hp, he⟩ :=
    analytic_product_branch (stationary_analytic hx₀) ha.ne' hb.ne' hdx hdq (hxT.prodMk_nhds hqT)
      (by simpa [hzero] using hactual)
  exact ⟨P, hp, hp₀, he⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
