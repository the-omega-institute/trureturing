/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: Joint value difference for the weighted design near the moving scale cap. -/

import D5.S3.Analytic.Asymptotics.StationarySliceTaylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature

/-! Physical depths identify the scaled feasible triangle with a capped unit-scale triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

open _root_.Asymptotics Filter Set
open scoped _root_.Asymptotics
open scoped ContDiff Topology
open AnchoredSamplingWeightedOuter
  (weightedCost weightedCost_eq_scalar weighted_outer_endpoint_criterion)
open AnchoredSamplingWeightedTransition
  (weighted_outer_unique_transition depthTriangle physicalDepth transformedCost
    weightedCost_eq_transformed transformedCost_strictConvex)
open AnchoredSamplingOptimizerPaths (scalar_map_invertible)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingStability (triplePositiveFactor)
open WeightedTransitionAnalytic
  (signedCost signedCost_analytic innerEquation innerEquation_analytic stationary_inner_axis
    inner_minimizer_stationary weighted_optimizer_root_analytic)
open WeightedTransitionQuadratic
  (weightedCost_root_slice scaleOneInnerCost weighted_optimal_right_parameters weighted_outer_quadratic_gap)
open WeightedTransitionOuterRegularity (analytic_root_hasDeriv)
open WeightedTransitionInnerCurvature
  (signed_cost_factor correctionU correctionV correction_analytic)

private theorem weightedCost_scale_normalization {α β γ t x v : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    (hx : 0 < x) (hxv : x < v) (hv : v ≤ 1) :
    weightedCost α β γ t x v = t ^ 3 * weightedCost α β γ 1 (t * x) (t * v) := by
  have hv₀ := hx.trans hxv
  have htx := mul_pos ht.1 hx
  have htxv := mul_lt_mul_of_pos_left hxv ht.1
  have htv : t * v ≤ 1 := (mul_le_mul_of_nonneg_left hv ht.1.le).trans_eq
    (mul_one t) |>.trans ht.2
  have hfactor {z : ℝ} (hz : 0 < z) :
      triplePositiveFactor t z = t ^ 2 * triplePositiveFactor 1 (t * z) := by
    unfold triplePositiveFactor
    simp only [one_mul]
    field_simp [ht.1.ne', hz.ne']
  rw [weightedCost_eq_scalar hα hβ hγ ht hx hxv hv,
    weightedCost_eq_scalar hα hβ hγ ⟨zero_lt_one, le_rfl⟩ htx htxv htv]
  change
    ((8 - 2 * (t * v)) * ((α + β) * triplePositiveFactor t x - α * t / (4 * x)) +
      (8 - 2 * (t * x)) * ((γ - α) * triplePositiveFactor t v + α * t / (4 * v))) /
        (v - x) =
      t ^ 3 *
        (((8 - 2 * (1 * (t * v))) *
          ((α + β) * triplePositiveFactor 1 (t * x) - α * 1 / (4 * (t * x))) +
          (8 - 2 * (1 * (t * x))) *
          ((γ - α) * triplePositiveFactor 1 (t * v) + α * 1 / (4 * (t * v)))) /
            (t * v - t * x))
  simp only [one_mul, mul_one]
  rw [hfactor hx, hfactor hv₀, ← mul_sub]
  field_simp [ht.1.ne', hx.ne', hv₀.ne', (sub_pos.mpr hxv).ne']

private def cappedPhysicalRatios (t : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ t}

private theorem physical_minimum_of_scaled {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun p : ℝ × ℝ => weightedCost α β γ t p.1 p.2) legalRatios z) :
    let w := (t * z.1, t * z.2)
    w ∈ cappedPhysicalRatios t ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ 1 p.1 p.2) (cappedPhysicalRatios t) w := by
  dsimp only
  refine ⟨⟨mul_pos ht.1 hz.1, mul_lt_mul_of_pos_left hz.2.1 ht.1, ?_⟩, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2.2 ht.1.le
  · intro p hp
    have hpt : (p.1 / t, p.2 / t) ∈ legalRatios :=
      ⟨div_pos hp.1 ht.1, div_lt_div_of_pos_right hp.2.1 ht.1, (div_le_one ht.1).2 hp.2.2⟩
    have h := hmin hpt
    change weightedCost α β γ t z.1 z.2 ≤ weightedCost α β γ t (p.1 / t) (p.2 / t) at h
    rw [weightedCost_scale_normalization hα hβ hγ ht hz.1 hz.2.1 hz.2.2,
      weightedCost_scale_normalization hα hβ hγ ht hpt.1 hpt.2.1 hpt.2.2,
      mul_div_cancel₀ _ ht.1.ne', mul_div_cancel₀ _ ht.1.ne'] at h
    exact le_of_mul_le_mul_left h (pow_pos ht.1 3)

private theorem optimal_root_with_cap {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    {z₁ z : ℝ × ℝ}
    (h₁ : z₁ ∈ legalRatios ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ 1 p.1 p.2) legalRatios z₁)
    (h : z ∈ legalRatios ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ t p.1 p.2) legalRatios z) :
    √(1 - t * z.2) = max (√(1 - t)) (√(1 - z₁.2)) := by
  obtain ⟨w, hw, hu, hc⟩ := weighted_outer_unique_transition hα hβ hγ
  have ht₁ : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : w = z₁ := (hu 1 ht₁).unique hw h₁
  rw [hc t ht z h, he]
  rcases le_total t z₁.2 with hle | hle
  · rw [min_eq_left hle, max_eq_left (Real.sqrt_le_sqrt (sub_le_sub_left hle 1))]
  · rw [min_eq_right hle, max_eq_right (Real.sqrt_le_sqrt (sub_le_sub_left hle 1))]

private theorem analytic_inner_slice {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hzero : innerEquation α β (0, (x, 0)) = 0) :
    ∃ X : ℝ × ℝ → ℝ, X (0, 0) = x ∧ ContDiffAt ℝ ω X (0, 0) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        0 < X p ∧ X p < 1 - p.2 ^ 2 ∧ innerEquation α β (p.1, (X p, p.2)) = 0 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => innerEquation α β (p.1.1, (p.2, p.1.2))
  have hF : ContDiffAt ℝ ω F ((0, 0), x) := by
    have hA := innerEquation_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
      (by simpa using hx.2)
    exact hA.comp ((0, 0), x)
      (show ContDiffAt ℝ ω (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.2, p.1.2)))
        ((0, 0), x) by fun_prop)
  let L := fderiv ℝ F ((0, 0), x) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  obtain ⟨d, hd, haxis⟩ := stationary_inner_axis hα hβ hx
  have haxis' : HasDerivAt (fun y => F ((0, 0), y)) d x := haxis.fst
  have hactual := ((hF.differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right ((0, 0) : ℝ × ℝ) x)).hasDerivAt
  have hL₁ : L 1 = d := hactual.deriv.symm.trans haxis'.deriv
  have hL : L.IsInvertible := scalar_map_invertible (by rw [hL₁]; exact hd.ne')
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let X := hF.implicitFunction hn hL
  have hX : ContDiffAt ℝ ω X (0, 0) := hF.contDiffAt_implicitFunction hn hL
  have hX₀ : X (0, 0) = x := hF.implicitFunction_apply_self hn hL
  have hstat : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), F (p, X p) = 0 := by
    have hbase : F ((0, 0), x) = 0 := hzero
    simpa only [hbase] using hF.eventually_apply_implicitFunction hn hL
  have hpos : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), 0 < X p :=
    hX.continuousAt.tendsto.eventually (Ioi_mem_nhds (hX₀.symm ▸ hx.1))
  let gap := fun p : ℝ × ℝ => 1 - p.2 ^ 2 - X p
  have hgap₀ : 0 < gap (0, 0) := by simpa [gap, hX₀] using sub_pos.mpr hx.2
  have hgapC : ContinuousAt gap (0, 0) :=
    (continuousAt_const.sub (continuous_snd.continuousAt.pow 2)).sub hX.continuousAt
  refine ⟨X, hX₀, hX, ?_⟩
  filter_upwards [hstat, hpos, hgapC.tendsto.eventually (Ioi_mem_nhds hgap₀)]
    with p hstationary hp hgap
  exact ⟨hp, sub_pos.mp hgap, hstationary⟩

private theorem physical_inner_coordinate {x q : ℝ} (hq : 0 ≤ q)
    (hx : x ∈ Ioo 0 (1 - q ^ 2)) :
    ∃ a ∈ Ioo 0 (1 - q), physicalDepth a = x := by
  let a := 1 - Real.sqrt (1 - x)
  have hx₁ : x < 1 := hx.2.trans_le (sub_le_self 1 (sq_nonneg q))
  have ha : 0 < a := by
    have he := Real.sqrt_lt_sqrt (sub_nonneg.mpr hx₁.le) (show 1 - x < 1 by linarith [hx.1])
    rw [Real.sqrt_one] at he
    exact sub_pos.mpr he
  have haq : q < Real.sqrt (1 - x) := by
    have he := Real.sqrt_lt_sqrt (sq_nonneg q) (show q ^ 2 < 1 - x by linarith [hx.2])
    simpa only [Real.sqrt_sq hq] using he
  refine ⟨a, ⟨ha, sub_lt_sub_left haq 1⟩, ?_⟩
  dsimp [a, physicalDepth]
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hx₁.le)]

private theorem stationary_inner_minimum {α β δ q x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : δ ≤ α) (hq : 0 ≤ q)
    (hx : x ∈ Ioo 0 (1 - q ^ 2)) (hzero : innerEquation α β (δ, (x, q)) = 0) :
    IsMinOn (fun y => weightedCost α β (α - δ) 1 y (1 - q ^ 2))
      (Ioo 0 (1 - q ^ 2)) x := by
  let b := 1 - q
  have hb₁ : b ≤ 1 := sub_le_self 1 hq
  have hb : physicalDepth b = 1 - q ^ 2 := by
    dsimp [b, physicalDepth]
    ring
  obtain ⟨a, ha, hPa⟩ := physical_inner_coordinate hq hx
  let g : ℝ → ℝ := fun y => weightedCost α β (α - δ) 1 y (1 - q ^ 2)
  let f : ℝ → ℝ := fun y => transformedCost α β (α - δ) (y, b)
  have hEq (y : ℝ) (hy : y ∈ Ioo 0 b) : g (physicalDepth y) = f y := by
    have hbdepth : physicalDepth b ≤ 1 := hb ▸ sub_le_self 1 (sq_nonneg q)
    simpa only [g, f, one_div, inv_one, div_one, one_pow, one_mul, hb] using
      (weightedCost_eq_transformed hα hβ.le (sub_nonneg.mpr hδ)
        ⟨zero_lt_one, le_rfl⟩ hy.1 hy.2 hb₁ hbdepth)
  have hx₁ : x < 1 := hx.2.trans_le (sub_le_self 1 (sq_nonneg q))
  have hsd : DifferentiableAt ℝ (fun y => signedCost α β (δ, (y, q))) x := by
    exact ((signedCost_analytic (p := (δ, (x, q))) hx.1 hx₁ hx.2).comp x
      (show ContDiffAt ℝ ω (fun y : ℝ => (δ, (y, q))) x by fun_prop)).differentiableAt (by simp)
  have hz : deriv (fun y => signedCost α β (δ, (y, q))) x = 0 := hzero
  have hs := hz ▸ hsd.hasDerivAt
  have hsg : g =ᶠ[𝓝 x] fun y => signedCost α β (δ, (y, q)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact weightedCost_root_slice hα hβ.le hδ hy.1 hq hy.2
  have hg : HasDerivAt g 0 (physicalDepth a) :=
    hPa.symm ▸ hs.congr_of_eventuallyEq hsg
  have hd : DifferentiableAt ℝ physicalDepth a := by
    unfold physicalDepth
    fun_prop
  have hfa : HasDerivAt f 0 a := by
    have he : f =ᶠ[𝓝 a] g ∘ physicalDepth := by
      filter_upwards [isOpen_Ioo.mem_nhds ha] with y hy
      exact (hEq y hy).symm
    simpa only [zero_mul] using (hg.comp a hd.hasDerivAt).congr_of_eventuallyEq he
  let L : ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ b)
  have hpre : L ⁻¹' depthTriangle 1 = Ioo 0 b := by
    ext y
    change (0 < y ∧ y < b ∧ b ≤ 1) ↔ (0 < y ∧ y < b)
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hb₁⟩⟩
  have hc := (transformedCost_strictConvex hα hβ (sub_nonneg.mpr hδ)).convexOn.comp_affineMap L
  rw [hpre] at hc
  have hai : a ∈ interior (Ioo 0 b) := by
    rw [isOpen_Ioo.interior_eq]
    exact ha
  have hamin : IsMinOn f (Ioo 0 b) a := by
    exact hc.isMinOn_of_rightDeriv_eq_zero
      hai
      (hfa.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a))
  intro y hy
  obtain ⟨c, hc, hPc⟩ := physical_inner_coordinate hq hy
  change g x ≤ g y
  rw [← hPa, ← hPc, hEq _ ha, hEq _ hc]
  exact hamin hc

attribute [local irreducible] weightedCost

private theorem reduced_cost_of_capped_minimum {α β δ t x q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : δ ≤ α) (ht : t ∈ Ioc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun p : ℝ × ℝ => weightedCost α β (α - δ) t p.1 p.2) legalRatios z)
    (hq : q = √(1 - t * z.2))
    (hx : x ∈ Ioo 0 (1 - q ^ 2)) (hzero : innerEquation α β (δ, (x, q)) = 0) :
    weightedCost α β (α - δ) t z.1 z.2 / t ^ 3 = signedCost α β (δ, (x, q)) := by
  have hγ := sub_nonneg.mpr hδ
  obtain ⟨hw, hminw⟩ := physical_minimum_of_scaled hα hβ.le hγ ht hz hmin
  change 0 < t * z.1 ∧ t * z.1 < t * z.2 ∧ t * z.2 ≤ t at hw
  have hq₀ : 0 ≤ q := by
    rw [hq]
    exact Real.sqrt_nonneg _
  have hq₂ : 1 - q ^ 2 = t * z.2 := by
    rw [hq, Real.sq_sqrt (sub_nonneg.mpr (hw.2.2.trans ht.2)), sub_sub_cancel]
  have hy : t * z.1 ∈ Ioo 0 (1 - q ^ 2) := by
    rw [hq₂]
    exact ⟨hw.1, hw.2.1⟩
  have hu : (x, 1 - q ^ 2) ∈ cappedPhysicalRatios t := by
    refine ⟨hx.1, hx.2, ?_⟩
    change 1 - q ^ 2 ≤ t
    rw [hq₂]
    exact hw.2.2
  have hforward : weightedCost α β (α - δ) 1 x (1 - q ^ 2) ≤
      weightedCost α β (α - δ) 1 (t * z.1) (1 - q ^ 2) :=
    stationary_inner_minimum hα hβ hδ hq₀ hx hzero hy
  have hback : weightedCost α β (α - δ) 1 (t * z.1) (t * z.2) ≤
      weightedCost α β (α - δ) 1 x (1 - q ^ 2) := hminw hu
  have he : weightedCost α β (α - δ) 1 x (1 - q ^ 2) =
      weightedCost α β (α - δ) 1 (t * z.1) (t * z.2) :=
    by
      apply le_antisymm _ hback
      conv_rhs => rw [← hq₂]
      exact hforward
  calc
    weightedCost α β (α - δ) t z.1 z.2 / t ^ 3 =
        (t ^ 3 * weightedCost α β (α - δ) 1 (t * z.1) (t * z.2)) / t ^ 3 := by
      rw [weightedCost_scale_normalization hα hβ.le hγ ht hz.1 hz.2.1 hz.2.2]
    _ = weightedCost α β (α - δ) 1 (t * z.1) (t * z.2) :=
      mul_div_cancel_left₀ _ (pow_ne_zero 3 ht.1.ne')
    _ = weightedCost α β (α - δ) 1 x (1 - q ^ 2) := he.symm
    _ = signedCost α β (δ, (x, q)) :=
      weightedCost_root_slice hα hβ.le hδ hx.1 hq₀ hx.2

private theorem signed_cost_shift {α β δ x q : ℝ} (hx : 0 < x)
    (hg : x < 1 - q ^ 2) :
    signedCost α β (δ, (x, q)) - signedCost α β (δ, (x, 0)) =
      q ^ 2 * correctionU α β (δ, (x, q)) - δ * q * correctionV (δ, (x, q)) := by
  have hs : 1 - x ≠ 0 := (sub_pos.mpr (hg.trans_le (sub_le_self 1 (sq_nonneg q)))).ne'
  have hv := (hx.trans hg).ne'
  have hgap : 1 - x - q ^ 2 ≠ 0 := by linarith
  exact signed_cost_factor α δ (scaleOneInnerCost α β x) x q hs hv hgap

private theorem correction_value_at_origin {α β x : ℝ} (hx : x < 1) :
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    correctionU α β (0, (x, 0)) = (4 - x) * D / (2 * (1 - x) ^ 2) ∧
    correctionV (0, (x, 0)) = (4 - x) / (1 - x) := by
  dsimp only
  have hs := (sub_pos.mpr hx).ne'
  constructor
  · simp only [correctionU]
    change
      (8 - 2 * x) * ((scaleOneInnerCost α β x + α / 4) /
        ((1 - x) * (1 - x - 0 ^ 2)) + α / (4 * (1 - 0 ^ 2) * (1 - x - 0 ^ 2)) -
        0 * _) = _
    norm_num
    field_simp [hs]
    ring
  · change (8 - 2 * x) / (2 * (1 - 0 ^ 2) ^ 2 * (1 - x - 0 ^ 2)) = _
    norm_num
    field_simp [hs]
    ring

private theorem slice_shift_error_bound {α β δ x q U V η : ℝ}
    (hx : 0 < x) (hg : x < 1 - q ^ 2) (hq : 0 ≤ q)
    (hU : |correctionU α β (δ, (x, q)) - U| ≤ η)
    (hV : |correctionV (δ, (x, q)) - V| ≤ η) :
    |signedCost α β (δ, (x, q)) - signedCost α β (δ, (x, 0)) -
        (U * q ^ 2 - V * δ * q)| ≤ η * (q ^ 2 + |δ| * q) := by
  rw [signed_cost_shift hx hg]
  have he : q ^ 2 * correctionU α β (δ, (x, q)) - δ * q * correctionV (δ, (x, q)) -
      (U * q ^ 2 - V * δ * q) =
      q ^ 2 * (correctionU α β (δ, (x, q)) - U) -
        (δ * q) * (correctionV (δ, (x, q)) - V) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (δ * q), abs_mul δ q, abs_of_nonneg (sq_nonneg q), abs_of_nonneg hq]
  calc
    _ ≤ q ^ 2 * η + (|δ| * q) * η :=
      add_le_add (mul_le_mul_of_nonneg_left hU (sq_nonneg q))
        (mul_le_mul_of_nonneg_left hV (mul_nonneg (abs_nonneg _) hq))
    _ = _ := by ring

private theorem fixed_inner_difference_error {α β δ x a b U V η : ℝ}
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxa : x < 1 - a ^ 2) (hxb : x < 1 - b ^ 2)
    (hU : ∀ q : ℝ, q = a ∨ q = b → |correctionU α β (δ, (x, q)) - U| ≤ η)
    (hV : ∀ q : ℝ, q = a ∨ q = b → |correctionV (δ, (x, q)) - V| ≤ η) :
    |signedCost α β (δ, (x, a)) - signedCost α β (δ, (x, b)) -
        (U * (a ^ 2 - b ^ 2) - V * δ * (a - b))| ≤
      η * (a ^ 2 + b ^ 2 + |δ| * (a + b)) := by
  let e (q : ℝ) := signedCost α β (δ, (x, q)) - signedCost α β (δ, (x, 0)) -
    (U * q ^ 2 - V * δ * q)
  have hea := slice_shift_error_bound hx hxa ha (hU a (Or.inl rfl)) (hV a (Or.inl rfl))
  have heb := slice_shift_error_bound hx hxb hb (hU b (Or.inr rfl)) (hV b (Or.inr rfl))
  calc
    _ = |e a - e b| := by congr 1; dsimp only [e]; ring
    _ ≤ |e a| + |e b| := abs_sub _ _
    _ ≤ η * (a ^ 2 + |δ| * a) + η * (b ^ 2 + |δ| * b) := add_le_add hea heb
    _ = _ := by ring

private theorem optimal_inner_difference_error {α β δ x y a b U V η : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : δ ≤ α)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Ioo 0 (1 - a ^ 2)) (hy : y ∈ Ioo 0 (1 - b ^ 2))
    (hxb : x < 1 - b ^ 2) (hya : y < 1 - a ^ 2)
    (hstatx : innerEquation α β (δ, (x, a)) = 0)
    (hstaty : innerEquation α β (δ, (y, b)) = 0)
    (hU : ∀ z q : ℝ, (z = x ∨ z = y) → (q = a ∨ q = b) →
      |correctionU α β (δ, (z, q)) - U| ≤ η)
    (hV : ∀ z q : ℝ, (z = x ∨ z = y) → (q = a ∨ q = b) →
      |correctionV (δ, (z, q)) - V| ≤ η) :
    |signedCost α β (δ, (x, a)) - signedCost α β (δ, (y, b)) -
        (U * (a ^ 2 - b ^ 2) - V * δ * (a - b))| ≤
      η * (a ^ 2 + b ^ 2 + |δ| * (a + b)) := by
  have hslice {z q : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hg : z < 1 - q ^ 2) :
      weightedCost α β (α - δ) 1 z (1 - q ^ 2) = signedCost α β (δ, (z, q)) :=
    weightedCost_root_slice hα hβ.le hδ hz hq hg
  have hmax : signedCost α β (δ, (x, a)) ≤ signedCost α β (δ, (y, a)) := by
    rw [← hslice hx.1 ha hx.2, ← hslice hy.1 ha hya]
    exact stationary_inner_minimum hα hβ hδ ha hx hstatx ⟨hy.1, hya⟩
  have hmin : signedCost α β (δ, (y, b)) ≤ signedCost α β (δ, (x, b)) := by
    rw [← hslice hy.1 hb hy.2, ← hslice hx.1 hb hxb]
    exact stationary_inner_minimum hα hβ hδ hb hy hstaty ⟨hx.1, hxb⟩
  have hex := abs_le.mp (fixed_inner_difference_error hx.1 ha hb hx.2 hxb
    (fun q hq => hU x q (Or.inl rfl) hq) (fun q hq => hV x q (Or.inl rfl) hq))
  have hey := abs_le.mp (fixed_inner_difference_error hy.1 ha hb hya hy.2
    (fun q hq => hU y q (Or.inr rfl) hq) (fun q hq => hV y q (Or.inr rfl) hq))
  exact abs_le.mpr ⟨hex.1.trans (sub_le_sub_right (sub_le_sub_left hmin _) _),
    (sub_le_sub_right (sub_le_sub_right hmax _) _).trans hey.2⟩

private theorem unit_outer_root_approximation {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {opt : ℝ → ℝ × ℝ} (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := (1 - x) / D
    let q := fun δ => √(1 - (opt δ).2)
    0 < C ∧ q 0 = 0 ∧
      (fun δ => q δ - max (C * δ) 0) =o[𝓝 (0 : ℝ)] (fun δ => δ) := by
  dsimp only
  let x := (opt 0).1
  let C := (1 - x) / (4 * scaleOneInnerCost α β x + α * (2 - x))
  let q := fun δ => √(1 - (opt δ).2)
  have hoptR : ∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ) :=
    fun δ hδ => hopt δ hδ.2
  obtain ⟨hC, hlim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hoptR
  change 0 < C at hC
  obtain ⟨P, hP, hP₀, hPR⟩ := weighted_optimizer_root_analytic hα hβ opt hoptR
  let Q := fun δ : ℝ => (P δ).2
  have hQ : ContDiffAt ℝ ω Q 0 := contDiffAt_snd.comp 0 hP.contDiffAt
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hQR : Q =ᶠ[𝓝[>] (0 : ℝ)] q :=
    hPR.mono (fun _ h => congrArg Prod.snd h)
  have hdQ : HasDerivAt Q C 0 :=
    analytic_root_hasDeriv (hQ.differentiableAt (by simp)) hQ₀ hQR hlim
  have hlinear : (fun δ => Q δ - C * δ) =o[𝓝 (0 : ℝ)] (fun δ => δ) := by
    simpa [hQ₀, smul_eq_mul, mul_comm] using hdQ.isLittleO
  have hleft (δ : ℝ) (hδ : δ ≤ 0) : q δ = 0 := by
    have htol : α ≤ α - δ := by linarith
    have he := (weighted_outer_endpoint_criterion hα.le hβ (hα.le.trans htol)).2.1.mpr htol
      1 ⟨zero_lt_one, le_rfl⟩ (opt δ) (hopt δ (hδ.trans hα.le))
    simp [q, he]
  refine ⟨hC, hleft 0 le_rfl, IsLittleO.of_bound fun η hη => ?_⟩
  filter_upwards [hlinear.bound hη, eventually_nhdsWithin_iff.mp hQR] with δ hδ hmatch
  change ‖q δ - max (C * δ) 0‖ ≤ η * ‖δ‖
  rcases le_or_gt δ 0 with hnonpos | hpos
  · rw [hleft δ hnonpos, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hC.le hnonpos), sub_zero,
      norm_zero]
    exact mul_nonneg hη.le (norm_nonneg _)
  · rw [max_eq_left (mul_nonneg hC.le hpos.le), ← hmatch hpos]
    exact hδ

private theorem reduced_cost_joint_remainder {ι : Type*} {l : Filter ι}
    {α β x U V : ℝ} {d a b radius : ι → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hU : correctionU α β (0, (x, 0)) = U) (hV : correctionV (0, (x, 0)) = V)
    {X : ℝ × ℝ → ℝ} (hX₀ : X (0, 0) = x) (hX : ContinuousAt X (0, 0))
    (hstat : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      0 < X p ∧ X p < 1 - p.2 ^ 2 ∧ innerEquation α β (p.1, (X p, p.2)) = 0)
    (hd : Tendsto d l (𝓝 0)) (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hdα : ∀ᶠ p in l, d p ≤ α) (ha₀ : ∀ᶠ p in l, 0 ≤ a p) (hb₀ : ∀ᶠ p in l, 0 ≤ b p)
    (hdO : d =O[l] radius) (haO : a =O[l] radius) (hbO : b =O[l] radius) :
    (fun p => signedCost α β (d p, (X (d p, a p), a p)) -
      signedCost α β (d p, (X (d p, b p), b p)) -
      (U * (a p ^ 2 - b p ^ 2) - V * d p * (a p - b p))) =o[l] (fun p => radius p ^ 2) := by
  let A p := X (d p, a p)
  let B p := X (d p, b p)
  have hA : Tendsto A l (𝓝 x) := by
    simpa only [hX₀, Function.comp_def] using hX.tendsto.comp (hd.prodMk_nhds ha)
  have hB : Tendsto B l (𝓝 x) := by
    simpa only [hX₀, Function.comp_def] using hX.tendsto.comp (hd.prodMk_nhds hb)
  have hgap {z q : ι → ℝ} (hz : Tendsto z l (𝓝 x)) (hq : Tendsto q l (𝓝 0)) :
      ∀ᶠ p in l, z p < 1 - q p ^ 2 := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hq.pow 2)
    have ht' : Tendsto (fun p => 1 - q p ^ 2) l (𝓝 1) := by simpa using ht
    exact hz.eventually_lt ht' hx.2
  have hsize : (fun p => a p ^ 2 + b p ^ 2 + |d p| * (a p + b p)) =O[l]
      (fun p => radius p ^ 2) := by
    simpa only [pow_two] using
      ((haO.mul haO).add (hbO.mul hbO)).add (hdO.abs_left.mul (haO.add hbO))
  refine IsLittleO.trans_isBigO (IsLittleO.of_bound fun η hη => ?_) hsize
  obtain ⟨hUc, hVc⟩ := correction_analytic (α := α) (β := β)
    (p := (0, (x, 0))) hx.1 hx.2 (by simpa using hx.2)
  have hbound {z q : ι → ℝ} (hz : Tendsto z l (𝓝 x)) (hq : Tendsto q l (𝓝 0)) :
      ∀ᶠ p in l, |correctionU α β (d p, (z p, q p)) - U| ≤ η ∧
        |correctionV (d p, (z p, q p)) - V| ≤ η := by
    have hp := hd.prodMk_nhds (hz.prodMk_nhds hq)
    have hUt : Tendsto (fun p => correctionU α β (d p, (z p, q p))) l (𝓝 U) :=
      hU ▸ hUc.continuousAt.tendsto.comp hp
    have hVt : Tendsto (fun p => correctionV (d p, (z p, q p))) l (𝓝 V) :=
      hV ▸ hVc.continuousAt.tendsto.comp hp
    filter_upwards [Metric.tendsto_nhds.mp hUt η hη, Metric.tendsto_nhds.mp hVt η hη]
      with p hu hv
    exact ⟨(Real.dist_eq _ _ ▸ hu).le, (Real.dist_eq _ _ ▸ hv).le⟩
  filter_upwards [(hd.prodMk_nhds ha).eventually hstat, (hd.prodMk_nhds hb).eventually hstat,
    hgap hA hb, hgap hB ha, hdα, ha₀, hb₀, hbound hA ha, hbound hA hb, hbound hB ha,
    hbound hB hb] with p hp₁ hp₂ hAb hBa hpα hpa hpb hAa hAb' hBa' hBb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (by positivity : 0 ≤ a p ^ 2 + b p ^ 2 + |d p| * (a p + b p))]
  have hall : ∀ z q : ℝ, (z = A p ∨ z = B p) → (q = a p ∨ q = b p) →
      |correctionU α β (d p, (z, q)) - U| ≤ η ∧ |correctionV (d p, (z, q)) - V| ≤ η := by
    rintro z q (rfl | rfl) (rfl | rfl)
    exacts [hAa, hAb', hBa', hBb]
  exact optimal_inner_difference_error hα.le hβ hpα hpa hpb
    ⟨hp₁.1, hp₁.2.1⟩ ⟨hp₂.1, hp₂.2.1⟩ hAb hBa hp₁.2.2 hp₂.2.2
    (fun z q hz hq => (hall z q hz hq).1) (fun z q hz hq => (hall z q hz hq).2)

private theorem max_root_error {ι : Type*} {l : Filter ι} {q c r e : ι → ℝ}
    (h : (fun p => q p - c p) =o[l] e) :
    (fun p => max (r p) (q p) - max (r p) (c p)) =o[l] e := by
  refine IsLittleO.of_bound fun η hη => ?_
  filter_upwards [h.bound hη] with p hp
  rw [Real.norm_eq_abs] at hp ⊢
  simpa only [max_comm (r p)] using (abs_max_sub_max_le_abs (q p) (c p) (r p)).trans hp

private theorem positive_part_polynomial {r c : ℝ} (hr : 0 ≤ r) :
    max r (max c 0) - c = max (r - c) 0 := by
  have hm : max r (max c 0) = max r c := by
    rw [max_comm c 0, ← max_assoc, max_eq_left hr]
  rw [hm, ← max_sub_sub_right, sub_self]

private theorem max_isBigO {ι : Type*} {l : Filter ι} {f g radius : ι → ℝ}
    (hf : f =O[l] radius) (hg : g =O[l] radius) :
    (fun p => max (f p) (g p)) =O[l] radius := by
  have h : (fun p => max (f p) (g p)) =O[l] (fun p => |f p| + |g p|) := by
    refine isBigO_of_le l fun p => ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (abs_nonneg (f p)) (abs_nonneg (g p)))]
    calc
      _ ≤ max |f p| |g p| := abs_max_le_max_abs_abs
      _ ≤ _ := max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  exact h.trans (hf.abs_left.add hg.abs_left)

private theorem quadratic_profile_difference {ι : Type*} {l : Filter ι}
    {q c r radius : ι → ℝ} (U : ℝ)
    (hr₀ : ∀ᶠ p in l, 0 ≤ r p)
    (hq : (fun p => q p - max (c p) 0) =o[l] radius)
    (hrO : r =O[l] radius) (hcO : c =O[l] radius) :
    (fun p => U * ((max (r p) (q p)) ^ 2 - q p ^ 2 - 2 * c p * (max (r p) (q p) - q p)) -
      U * ((max (r p - c p) 0) ^ 2 - (max (-c p) 0) ^ 2)) =o[l] (fun p => radius p ^ 2) := by
  let b p := max (c p) 0
  let a p := max (r p) (b p)
  have hbO : b =O[l] radius := max_isBigO hcO (isBigO_zero _ _)
  have haO : a =O[l] radius := max_isBigO hrO hbO
  have hqO : q =O[l] radius := (hq.isBigO.add hbO).congr_left (fun p => sub_add_cancel _ _)
  have hclip := max_root_error (r := r) hq
  have hclipO := max_isBigO hrO hqO
  have hsq (f g : ι → ℝ) (hf : f =O[l] radius) (hg : g =O[l] radius)
      (hfg : (fun p => f p - g p) =o[l] radius) :
      (fun p => (f p - c p) ^ 2 - (g p - c p) ^ 2) =o[l] (fun p => radius p ^ 2) := by
    have hsum := (hf.sub hcO).add (hg.sub hcO)
    exact (hfg.mul_isBigO hsum).congr (fun p => by ring) (fun _ => by ring)
  have hdiff := ((hsq (fun p => max (r p) (q p)) a hclipO haO hclip).sub
    (hsq q b hqO hbO hq)).const_mul_left U
  refine hdiff.congr' ?_ EventuallyEq.rfl
  filter_upwards [hr₀] with p hp
  have ha : a p - c p = max (r p - c p) 0 := positive_part_polynomial hp
  have hb : b p - c p = max (-c p) 0 := by
    change max (c p) 0 - c p = _
    rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
  change U * (((max (r p) (q p) - c p) ^ 2 - (a p - c p) ^ 2) -
    ((q p - c p) ^ 2 - (b p - c p) ^ 2)) = _
  rw [ha, hb]
  ring

/-- The joint cost penalty of the moving scale cap, with a remainder uniform
across the active and inactive portions of the threshold. -/
theorem weighted_moving_scale_penalty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ × ℝ → ℝ × ℝ)
    (hopt : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - p.2) p.1 z.1 z.2) legalRatios (opt p)) :
    let x := (opt (1, 0)).1
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := (1 - x) / D
    let K := (4 - x) * D / (1 - x) ^ 2
    let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
    let r := fun p : ℝ × ℝ => √(1 - p.1)
    (fun p => m p / p.1 ^ 3 - m (1, p.2) -
      K / 2 * ((max (r p - C * p.2) 0) ^ 2 - (max (-(C * p.2)) 0) ^ 2))
      =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)]
      (fun p => (r p + |p.2|) ^ 2) := by
  dsimp only
  let l := 𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)
  let x := (opt (1, 0)).1
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := (1 - x) / D
  let U := (4 - x) * D / (2 * (1 - x) ^ 2)
  let V := (4 - x) / (1 - x)
  let m (p : ℝ × ℝ) := weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
  let r (p : ℝ × ℝ) := √(1 - p.1)
  let d : ℝ × ℝ → ℝ := Prod.snd
  let c (p : ℝ × ℝ) := C * d p
  let b (p : ℝ × ℝ) := √(1 - (opt (1, d p)).2)
  let a (p : ℝ × ℝ) := max (r p) (b p)
  let radius (p : ℝ × ℝ) := r p + |d p|
  have ht₁ : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hunit (δ : ℝ) (hδ : δ ≤ α) :
      opt (1, δ) ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    hopt (1, δ) ⟨ht₁, hδ⟩
  have hzero := hunit 0 hα.le
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  obtain ⟨hC, hb₀, hbq⟩ := unit_outer_root_approximation hα hβ hunit
  have hstat₀ := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, √(1 - (opt (1, 0)).2))) = 0 at hstat₀
  change √(1 - (opt (1, 0)).2) = 0 at hb₀
  rw [hb₀] at hstat₀
  obtain ⟨X, hX₀, hX, hstat⟩ := analytic_inner_slice hα hβ hx hstat₀
  have hd : Tendsto d l (𝓝 0) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto r l (𝓝 0) := by
    have hrc : ContinuousAt r (1, 0) := by dsimp only [r]; fun_prop
    have hr₀ : r (1, 0) = 0 := by simp [r]
    exact hr₀ ▸ hrc.tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto c l (𝓝 0) := by simpa only [mul_zero] using hd.const_mul C
  have hbq' : (fun p => b p - max (c p) 0) =o[l] d := hbq.comp_tendsto hd
  have hb : Tendsto b l (𝓝 0) := by
    have hpos : Tendsto (fun p => max (c p) 0) l (𝓝 (max 0 0)) :=
      hc.max tendsto_const_nhds
    have he := (hbq'.tendsto_zero_of_tendsto hd).add hpos
    simpa only [max_self, add_zero, sub_add_cancel] using he
  have ha : Tendsto a l (𝓝 0) := by simpa only [max_self] using hr.max hb
  have hr₀ (p : ℝ × ℝ) : 0 ≤ r p := Real.sqrt_nonneg _
  have hbnonneg (p : ℝ × ℝ) : 0 ≤ b p := Real.sqrt_nonneg _
  have ha₀ (p : ℝ × ℝ) : 0 ≤ a p := (hr₀ p).trans (le_max_left _ _)
  have hn (p : ℝ × ℝ) : ‖radius p‖ = r p + |d p| := by
    exact Real.norm_of_nonneg (add_nonneg (hr₀ p) (abs_nonneg _))
  have hdO : d =O[l] radius := isBigO_of_le l fun p => by
    rw [hn, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (hr₀ p)
  have hrO : r =O[l] radius := isBigO_of_le l fun p => by
    rw [hn, Real.norm_of_nonneg (hr₀ p)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hcO : c =O[l] radius := hdO.const_mul_left C
  have hbqr := hbq'.trans_isBigO hdO
  have hbO : b =O[l] radius :=
    (hbqr.isBigO.add (max_isBigO hcO (isBigO_zero _ _))).congr_left
      (fun p => sub_add_cancel _ _)
  have haO : a =O[l] radius := max_isBigO hrO hbO
  have hdom : ∀ᶠ p in l, p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α := self_mem_nhdsWithin
  have hdα : ∀ᶠ p in l, d p ≤ α := hdom.mono fun _ hp => hp.2
  obtain ⟨hU, hV⟩ := correction_value_at_origin (α := α) (β := β) hx.2
  change correctionU α β (0, (x, 0)) = U at hU
  change correctionV (0, (x, 0)) = V at hV
  have herror := reduced_cost_joint_remainder hα hβ hx hU hV hX₀ hX.continuousAt hstat
    hd ha hb hdα (Eventually.of_forall ha₀) (Eventually.of_forall hbnonneg) hdO haO hbO
  have hD : D ≠ 0 := by
    change 0 < C at hC
    intro h
    simp [C, h] at hC
  have hcoeff : V = 2 * U * C := by
    dsimp only [V, U, C]
    field_simp [hD, (sub_pos.mpr hx.2).ne']
  have hprofile := quadratic_profile_difference U (Eventually.of_forall hr₀) hbqr hrO hcO
  have hmatches : ∀ᶠ p in l,
      m p / p.1 ^ 3 - m (1, d p) =
        signedCost α β (d p, (X (d p, a p), a p)) -
        signedCost α β (d p, (X (d p, b p), b p)) := by
    filter_upwards [hdom, (hd.prodMk_nhds ha).eventually hstat,
      (hd.prodMk_nhds hb).eventually hstat]
      with p hp hpa hpb
    have hoptp := hopt p hp
    have hopt₁ := hunit (d p) hp.2
    have hclip : a p = √(1 - p.1 * (opt p).2) :=
      (optimal_root_with_cap hα.le hβ (sub_nonneg.mpr hp.2) hp.1 hopt₁ hoptp).symm
    have hcost := reduced_cost_of_capped_minimum hα.le hβ hp.2 hp.1 hoptp.1 hoptp.2 hclip
      ⟨hpa.1, hpa.2.1⟩ hpa.2.2
    have hbroot : b p = √(1 - 1 * (opt (1, d p)).2) := by simp [b]
    have hcost₁ := reduced_cost_of_capped_minimum hα.le hβ hp.2 ht₁ hopt₁.1 hopt₁.2 hbroot
      ⟨hpb.1, hpb.2.1⟩ hpb.2.2
    simp only [one_pow, div_one] at hcost₁
    exact congrArg₂ (· - ·) hcost hcost₁
  refine (herror.add hprofile).congr' ?_ EventuallyEq.rfl
  filter_upwards [hmatches] with p hp
  change _ = m p / p.1 ^ 3 - m (1, d p) -
    ((4 - x) * D / (1 - x) ^ 2 / 2) *
      ((max (r p - c p) 0) ^ 2 - (max (-c p) 0) ^ 2)
  rw [hp, hcoeff]
  have hK : (4 - x) * D / (1 - x) ^ 2 / 2 = U := by
    rw [div_div, mul_comm ((1 - x) ^ 2) 2]
  rw [hK]
  change _ - (U * (a p ^ 2 - b p ^ 2) - 2 * U * C * d p * (a p - b p)) +
    (U * (a p ^ 2 - b p ^ 2 - 2 * c p * (a p - b p)) - _) = _
  dsimp only [c]
  ring

private theorem quarticOfClippingRemainder {g d : ℝ → ℝ} {K c : ℝ}
    (hd : Tendsto (fun δ => d δ / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hrem : (fun δ => g δ - K / 2 * d δ ^ 2) =o[𝓝[>] (0 : ℝ)] (fun δ => d δ ^ 2)) :
    Tendsto (fun δ => g δ / δ ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * c ^ 2)) := by
  let err : ℝ → ℝ := fun δ => g δ - K / 2 * d δ ^ 2
  have h0 : Tendsto (fun δ => err δ / d δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hrem.tendsto_div_nhds_zero
  have hsq : Tendsto (fun δ => (d δ / δ ^ 2) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 2)) :=
    hd.pow 2
  have hlim := ((tendsto_const_nhds (x := K / 2)).mul hsq).add (h0.mul hsq)
  rw [zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hrem.eventually_mul_div_cancel] with δ he
  change err δ / d δ ^ 2 * d δ ^ 2 = err δ at he
  rw [div_pow, ← pow_mul]
  rw [show (2 : ℕ) * 2 = 4 by decide]
  rw [← mul_div_assoc, ← mul_div_assoc, he, ← add_div]
  rw [show K / 2 * d δ ^ 2 + err δ = g δ by simp [err]]

private theorem clippedDistanceLimit {q : ℝ → ℝ} {C E offset : ℝ}
    (hq : Tendsto (fun δ => (q δ - C * δ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 E)) :
    Tendsto (fun δ => max (C * δ + offset * δ ^ 2 - q δ) 0 / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (max (offset - E) 0)) := by
  have hlim : Tendsto (fun δ => max (offset - (q δ - C * δ) / δ ^ 2) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (max (offset - E) 0)) :=
    (tendsto_const_nhds.sub hq).max tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  have hδpos : 0 < δ := hδ
  rw [← max_div_div_right (sq_nonneg δ), zero_div]
  congr 1
  field_simp [hδpos.ne']
  ring

private theorem reduced_optimum_stationary {α β δ a : ℝ}
    {X : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hδα : δ ≤ α)
    (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun p : ℝ × ℝ => weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z)
    (ha : a = √(1 - z.2)) (haPos : 0 < a)
    (hps : ∀ᶠ p in 𝓝 (δ, a), 0 < X p ∧ X p < 1 - p.2 ^ 2 ∧
      innerEquation α β (p.1, (X p, p.2)) = 0)
    (hdiff : DifferentiableAt ℝ (fun u => signedCost α β (δ, (X (δ, u), u))) a) :
    HasDerivAt (fun u => signedCost α β (δ, (X (δ, u), u))) 0 a := by
  let f : ℝ → ℝ := fun u => signedCost α β (δ, (X (δ, u), u))
  have hs := hps.self_of_nhds
  have he := reduced_cost_of_capped_minimum hα hβ hδα
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hz hmin
    (by simpa using ha) ⟨hs.1, hs.2.1⟩ hs.2.2
  simp only [one_pow, div_one] at he
  have hp : Tendsto (fun u : ℝ => (δ, u)) (𝓝 a) (𝓝 (δ, a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm : IsLocalMin f a := by
    filter_upwards [hp.eventually hps, Ioi_mem_nhds haPos] with u hu huPos
    have hmem : (X (δ, u), 1 - u ^ 2) ∈ legalRatios :=
      ⟨hu.1, hu.2.1, sub_le_self 1 (sq_nonneg u)⟩
    have h₀ : 0 ≤ u := (show 0 < u from huPos).le
    have hx : 0 < X (δ, u) := hu.1
    have hg : X (δ, u) < 1 - u ^ 2 := hu.2.1
    change f a ≤ f u
    rw [show f a = _ from he.symm]
    rw [show f u = weightedCost α β (α - δ) 1 (X (δ, u)) (1 - u ^ 2) from
      (weightedCost_root_slice hα hβ.le hδα hx h₀ hg).symm]
    exact hmin (show (X (δ, u), 1 - u ^ 2) ∈ legalRatios from hmem)
  have hd := hdiff.hasDerivAt
  change HasDerivAt f (deriv f a) a at hd
  rw [hm.deriv_eq_zero] at hd
  exact hd


/-- The normalized cost penalty on a quadratic cap offset has a fourth-order limit. -/
theorem weighted_quartic_moving_cap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (offset : ℝ)
    (opt : ℝ × ℝ → ℝ × ℝ)
    (hopt : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - p.2) p.1 z.1 z.2) legalRatios (opt p)) :
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let K := (4 - x) * D / s ^ 2
    let r := fun δ => C * δ + offset * δ ^ 2
    let t := fun δ => 1 - (r δ) ^ 2
    let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
    Tendsto (fun δ => (m (t δ, δ) / (t δ) ^ 3 - m (1, δ)) / δ ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * (max (offset - E) 0) ^ 2)) := by
  dsimp only
  let l := 𝓝[>] (0 : ℝ)
  let x := (opt (1, 0)).1
  let s := 1 - x
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := s / D
  let E := 2 * s * (2 * s + 1) / D ^ 2
  let K := (4 - x) * D / s ^ 2
  let r := fun δ : ℝ => C * δ + offset * δ ^ 2
  let t := fun δ : ℝ => 1 - (r δ) ^ 2
  let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
  let a := fun δ : ℝ => √(1 - (opt (1, δ)).2)
  let b := fun δ : ℝ => max (r δ) (a δ)
  change Tendsto (fun δ => (m (t δ, δ) / (t δ) ^ 3 - m (1, δ)) / δ ^ 4)
    l (𝓝 (K / 2 * (max (offset - E) 0) ^ 2))
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hunit (δ : ℝ) (hδ : δ ≤ α) :
      opt (1, δ) ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    hopt (1, δ) ⟨h1, hδ⟩
  have hunitR : ∀ δ ∈ Icc (0 : ℝ) α, opt (1, δ) ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    fun δ hδ => hunit δ hδ.2
  obtain ⟨hC, ha₀, haApprox⟩ := unit_outer_root_approximation hα hβ hunit
  change 0 < C at hC
  change a 0 = 0 at ha₀
  have hzero := hunit 0 hα.le
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  have hbaseline := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, a 0)) = 0 at hbaseline
  rw [ha₀] at hbaseline
  obtain ⟨X, hX₀, hX, hstat⟩ := analytic_inner_slice hα hβ hx hbaseline
  let F : ℝ × ℝ → ℝ := fun p => signedCost α β (p.1, (X p, p.2))
  have hF : ContDiffAt ℝ 2 F (0, 0) := by
    have hs := signedCost_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
      (by simpa using hx.2)
    have hP : ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, (X p, p.2))) (0, 0) := by
      exact contDiffAt_fst.prodMk (hX.prodMk contDiffAt_snd)
    have hs' : ContDiffAt ℝ ω (signedCost α β) ((fun p : ℝ × ℝ => (p.1, (X p, p.2))) (0, 0)) := by
      simpa [hX₀] using hs
    have hh := hs'.comp ((0, 0) : ℝ × ℝ) hP
    exact hh.of_le (by simp)
  obtain ⟨hU, hV⟩ := correction_value_at_origin (α := α) (β := β) hx.2
  have hU' : correctionU α β (0, (x, 0)) = K / 2 := by
    change _ = (4 - x) * D / s ^ 2 / 2
    rw [hU]
    dsimp only [D, s]
    rw [div_div, mul_comm ((1 - x) ^ 2) 2]
  have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : (fun q => F (0, q) - F (0, 0) - K / 2 * q ^ 2) =o[l] (fun q => q ^ 2) := by
    have hqpos : ∀ᶠ q in l, 0 ≤ q := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
      exact (show 0 < q from hq).le
    have hh := reduced_cost_joint_remainder (l := l) (d := fun _ => 0) (a := fun q => q)
      (b := fun _ => 0) (radius := fun q => q) hα hβ hx hU' hV hX₀ hX.continuousAt hstat
      tendsto_const_nhds hδ tendsto_const_nhds (Eventually.of_forall fun _ => hα.le)
      hqpos
      (Eventually.of_forall fun _ => le_rfl) (isBigO_zero _ _) (isBigO_refl _ l) (isBigO_zero _ _)
    simpa [F] using hh
  have haT : Tendsto a l (𝓝 0) := by
    have hpos : Tendsto (fun δ : ℝ => max (C * δ) 0) l (𝓝 0) := by
      simpa using (hδ.const_mul C).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hsmall : (fun δ => a δ - max (C * δ) 0) =o[l] (fun δ => δ) :=
      haApprox.mono nhdsWithin_le_nhds
    simpa only [add_zero, zero_add, sub_add_cancel] using
      (hsmall.tendsto_zero_of_tendsto hδ).add hpos
  have hrT : Tendsto r l (𝓝 0) := by
    simpa [r] using (hδ.const_mul C).add ((hδ.pow 2).const_mul offset)
  have hbT : Tendsto b l (𝓝 0) := by simpa [b] using hrT.max haT
  have hab : ∀ᶠ δ in l, a δ ≤ b δ := Eventually.of_forall fun _ => le_max_right _ _
  have hright : ∀ᶠ δ in l, 0 < δ ∧ δ ≤ α :=
    weighted_optimal_right_parameters hα
  have hstatLoc := hstat.eventually_nhds
  have hFLoc := hF.eventually (by simp)
  have haStat : ∀ᶠ δ in l, HasDerivAt (fun u => F (δ, u)) 0 (a δ) := by
    filter_upwards [hright, (hδ.prodMk_nhds haT).eventually hstatLoc,
      (hδ.prodMk_nhds haT).eventually hFLoc] with δ hδr hst hdf
    have ho := hunit δ hδr.2
    have hv : (opt (1, δ)).2 < 1 :=
      (weighted_outer_endpoint_criterion hα.le hβ (sub_nonneg.mpr hδr.2)).2.2
        (by linarith [hδr.1]) (opt (1, δ)) ho
    have hdiff : DifferentiableAt ℝ (fun u => F (δ, u)) (a δ) :=
      (hdf.comp (a δ) (by fun_prop)).differentiableAt (by norm_num)
    exact reduced_optimum_stationary hα.le hβ hδr.2 ho.1 ho.2 rfl
      (Real.sqrt_pos.mpr (sub_pos.mpr hv)) hst hdiff
  have hrem : (fun δ => F (δ, b δ) - F (δ, a δ) -
      K / 2 * (b δ - a δ) ^ 2) =o[l] (fun δ => (b δ - a δ) ^ 2) :=
    D5.S3.Analytic.Asymptotics.StationarySliceTaylor.stationary_slice_remainder
      (F := F) (a := a) (b := b) (U := K / 2) hF hbase haT hbT hab haStat
  have hqE := (WeightedOuterRootSecondOrder.weighted_outer_root_second_order hα hβ
    (fun δ => opt (1, δ)) hunitR).2
  change Tendsto (fun δ => (a δ - C * δ) / δ ^ 2) l (𝓝 E) at hqE
  have hd : Tendsto (fun δ => (b δ - a δ) / δ ^ 2) l (𝓝 (max (offset - E) 0)) := by
    simpa only [r, b, ← max_sub_sub_right, sub_self] using clippedDistanceLimit (offset := offset) hqE
  have hrpos : ∀ᶠ δ in l, 0 ≤ r δ := by
    have hC' : Tendsto (fun δ : ℝ => C + offset * δ) l (𝓝 C) := by
      simpa using (tendsto_const_nhds (x := C)).add (hδ.const_mul offset)
    filter_upwards [hC'.eventually (Ioi_mem_nhds hC), hright] with δ hC' hp
    have hp' : 0 < C + offset * δ := hC'
    change 0 ≤ C * δ + offset * δ ^ 2
    nlinarith only [mul_nonneg hp'.le hp.1.le]
  have ht : ∀ᶠ δ in l, t δ ∈ Ioc 0 1 := by
    filter_upwards [((hrT.pow 2).eventually (Iio_mem_nhds (show (0 : ℝ)^2 < 1 by norm_num)))]
      with δ h
    exact ⟨sub_pos.mpr h, sub_le_self _ (sq_nonneg _)⟩
  have hmatch : (fun δ => F (δ, b δ) - F (δ, a δ)) =ᶠ[l]
      fun δ => m (t δ, δ) / (t δ) ^ 3 - m (1, δ) := by
    filter_upwards [hright, hrpos, ht, (hδ.prodMk_nhds haT).eventually hstat,
      (hδ.prodMk_nhds hbT).eventually hstat] with δ hδr hpos ht hsa hsb
    have ho := hopt (t δ, δ) ⟨ht, hδr.2⟩
    have hunitδ := hunit δ hδr.2
    have hrEq : √(1 - t δ) = r δ := by
      dsimp only [t]
      rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]
    have hbEq : b δ = √(1 - t δ * (opt (t δ, δ)).2) := by
      rw [show b δ = max (r δ) (a δ) from rfl, ← hrEq]
      exact (optimal_root_with_cap hα.le hβ (sub_nonneg.mpr hδr.2) ht hunitδ ho).symm
    have hcb := reduced_cost_of_capped_minimum hα.le hβ hδr.2 ht ho.1 ho.2 hbEq
      ⟨hsb.1, hsb.2.1⟩ hsb.2.2
    have haEq : a δ = √(1 - 1 * (opt (1, δ)).2) := by simp [a]
    have hca := reduced_cost_of_capped_minimum hα.le hβ hδr.2 h1 hunitδ.1 hunitδ.2 haEq
      ⟨hsa.1, hsa.2.1⟩ hsa.2.2
    simp only [one_pow, div_one] at hca
    exact congrArg₂ (· - ·) hcb.symm hca.symm
  refine (quarticOfClippingRemainder (g := fun δ => F (δ, b δ) - F (δ, a δ))
    (d := fun δ => b δ - a δ) (K := K) hd hrem).congr' ?_
  filter_upwards [hmatch] with δ h
  exact congrArg (fun y : ℝ => y / δ ^ 4) h

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
