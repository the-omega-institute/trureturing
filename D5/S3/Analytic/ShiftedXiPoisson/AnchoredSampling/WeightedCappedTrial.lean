/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: An adjusted gradient and the finite-scale cap slack bound both physical depth errors. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTrialGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A distance certificate for a feasible trial on a finite-scale weighted sampling triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedTrial

open WeightedOuterTransitionSign (cost_differentiable)
open WeightedOuterResidual (innerWeightTerm)
open WeightedTrialGradient (inner_weight_sub_joint_square_convex)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)

private theorem joint_curvature_of_nonnegative_weights {α β γ : ℝ}
    (hAlpha : 0 ≤ α) (hBeta : 0 < β) (hGamma : 0 ≤ γ) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => transformedCost α β γ z - (81 * β / 32) / 2 * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hCurvature := inner_weight_sub_joint_square_convex hBeta
  have hBase : ConvexOn ℝ (depthTriangle 1) (transformedCost α 0 γ) := by
    rcases eq_or_lt_of_le hAlpha with rfl | hAlphaPos
    · rcases eq_or_lt_of_le hGamma with rfl | hGammaPos
      · exact (convexOn_const (0 : ℝ) hCurvature.1).congr
          (fun z _ => by simp [transformedCost])
      · exact (transformedCost_strictConvex_of_positive le_rfl le_rfl hGammaPos.le
          (.inr (.inr hGammaPos))).convexOn
    · exact (transformedCost_strictConvex_of_positive hAlphaPos.le le_rfl hGamma
        (.inl hAlphaPos)).convexOn
  refine (hBase.add hCurvature).congr ?_
  intro z _
  simp only [Pi.add_apply, transformedCost, innerWeightTerm, zero_mul, add_zero]
  ring

private theorem capped_minimizer_derivative_bound {c m : ℝ}
    {F : (ℝ × ℝ) → ℝ} {x y : ℝ × ℝ}
    (hConvex : ConvexOn ℝ (depthTriangle c) (fun z => F z - m / 2 * (z.1 ^ 2 + z.2 ^ 2)))
    (hDiff : ∀ z ∈ depthTriangle c, DifferentiableAt ℝ F z)
    (hx : x ∈ depthTriangle c) (hy : y ∈ depthTriangle c)
    (hMin : IsMinOn F (depthTriangle c) y) :
    m * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ≤ fderiv ℝ F x (x - y) := by
  let direction := x - y
  let path : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap y x
  let shifted := fun r : ℝ => F (path r) - m / 2 * ((path r).1 ^ 2 + (path r).2 ^ 2)
  have hPath (r : ℝ) (hr : r ∈ Icc 0 1) : path r ∈ depthTriangle c := by
    simpa only [path, AffineMap.lineMap_apply_module] using
      hConvex.1 hy hx (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
  have hShifted : ConvexOn ℝ (Icc 0 1) shifted :=
    (hConvex.comp_affineMap path).subset hPath (convex_Icc ..)
  have hFirst (r : ℝ) : HasDerivAt (fun t => (path t).1) direction.1 r := by
    simpa only [path, direction, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
      Prod.fst_add, Prod.snd_add, smul_eq_mul, id_eq, one_mul] using
      ((hasDerivAt_id r).mul_const (x.1 - y.1)).add_const y.1
  have hSecond (r : ℝ) : HasDerivAt (fun t => (path t).2) direction.2 r := by
    simpa only [path, direction, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
      Prod.fst_add, Prod.snd_add, smul_eq_mul, id_eq, one_mul] using
      ((hasDerivAt_id r).mul_const (x.2 - y.2)).add_const y.2
  have hShiftedDeriv (r : ℝ) (hr : r ∈ Icc 0 1) :
      HasDerivAt shifted
        (fderiv ℝ F (path r) direction -
          m / 2 * (2 * (path r).1 * direction.1 + 2 * (path r).2 * direction.2)) r := by
    have hPair : HasDerivAt (fun t => path t) direction r := by
      simpa only [Prod.mk.eta] using (hFirst r).prodMk (hSecond r)
    have hCost := (hDiff _ (hPath r hr)).hasFDerivAt.comp_hasDerivAt r hPair
    convert hCost.sub ((((hFirst r).pow 2).add ((hSecond r).pow 2)).const_mul (m / 2)) using 1
    · rfl
    · norm_num [Nat.reduceSub]
  have hZero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hOne : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hMonotone := hShifted.monotoneOn_deriv
    (fun r hr => (hShiftedDeriv r hr).differentiableAt) hZero hOne (by norm_num)
  rw [(hShiftedDeriv 0 hZero).deriv, (hShiftedDeriv 1 hOne).deriv] at hMonotone
  simp only [path, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hMonotone
  have hNonneg : 0 ≤ fderiv ℝ F y direction :=
    hMin.isLocalMinOn.hasFDerivWithinAt_nonneg (hDiff y hy).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hConvex.1.segment_subset hy hx))
  have hFirstDir : direction.1 = x.1 - y.1 := rfl
  have hSecondDir : direction.2 = x.2 - y.2 := rfl
  rw [hFirstDir, hSecondDir] at hMonotone
  change m * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ≤ fderiv ℝ F x direction
  nlinarith only [hMonotone, hNonneg]

private theorem capped_quadratic_bound {m d r slack : ℝ} (hm : 0 < m) (hslack : 0 ≤ slack)
    (h : m * d ^ 2 ≤ r * d + slack) :
    d ≤ (r + Real.sqrt (r ^ 2 + 4 * m * slack)) / (2 * m) := by
  have hdisc : 0 ≤ r ^ 2 + 4 * m * slack := by positivity
  have hsq : (2 * m * d - r) ^ 2 ≤ r ^ 2 + 4 * m * slack := by
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * m by positivity)]
  have hroot : 2 * m * d - r ≤ Real.sqrt (r ^ 2 + 4 * m * slack) := by
    calc
      2 * m * d - r ≤ |2 * m * d - r| := le_abs_self _
      _ = Real.sqrt ((2 * m * d - r) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (r ^ 2 + 4 * m * slack) := Real.sqrt_le_sqrt hsq
  exact (le_div_iff₀ (by positivity : 0 < 2 * m)).2 (by linarith)

private theorem capped_residual_bound {c m multiplier : ℝ} {F : (ℝ × ℝ) → ℝ} {x y : ℝ × ℝ}
    (hm : 0 < m) (hmultiplier : 0 ≤ multiplier)
    (hConvex : ConvexOn ℝ (depthTriangle c) (fun z => F z - m / 2 * (z.1 ^ 2 + z.2 ^ 2)))
    (hDiff : ∀ z ∈ depthTriangle c, DifferentiableAt ℝ F z)
    (hx : x ∈ depthTriangle c) (hy : y ∈ depthTriangle c)
    (hMin : IsMinOn F (depthTriangle c) y) :
    let distance := Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)
    let residual := Real.sqrt ((fderiv ℝ F x (1, 0)) ^ 2 + (fderiv ℝ F x (0, 1) + multiplier) ^ 2)
    distance ≤ (residual + Real.sqrt (residual ^ 2 + 4 * m * (multiplier * (c - x.2)))) / (2 * m) := by
  dsimp only
  set u := x.1 - y.1
  set v := x.2 - y.2
  set p := fderiv ℝ F x (1, 0)
  set q := fderiv ℝ F x (0, 1)
  have hxCap : x.2 ≤ c := hx.2.2
  have hyCap : y.2 ≤ c := hy.2.2
  refine capped_quadratic_bound hm (mul_nonneg hmultiplier (sub_nonneg.mpr hxCap)) ?_
  rw [Real.sq_sqrt (by positivity)]
  have hDir := capped_minimizer_derivative_bound hConvex hDiff hx hy hMin
  have hDecompose : x - y = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [u, v]
  rw [hDecompose, map_add, map_smul, map_smul] at hDir
  change m * (u ^ 2 + v ^ 2) ≤ u * p + v * q at hDir
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2)) ![p, q + multiplier] ![u, v]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hCS
  have hCapSlack := mul_le_mul_of_nonneg_left (sub_le_sub_right hyCap x.2) hmultiplier
  have hv : v = x.2 - y.2 := rfl
  nlinarith only [hDir, hCS, hCapSlack, congrArg (multiplier * ·) hv]

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign


/-- An adjusted gradient and the cap slack certify finite-scale transformed distance and physical depth errors. -/
theorem weighted_capped_trial_certificate {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ t : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → t ∈ Ioo (0 : ℝ) 1 →
    let F := fun z => readCost (β, γ, z)
    let c := depthCoordinate t
    let m := 81 * β / 32
    ∃ y ∈ legalRatios, IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios y ∧
      ∀ x ∈ legalRatios, ∀ {multiplier R : ℝ}, 0 ≤ multiplier →
        let trial := transformRatios t x
        Real.sqrt ((fderiv ℝ F trial (1, 0)) ^ 2 + (fderiv ℝ F trial (0, 1) + multiplier) ^ 2) ≤ R →
        let target := transformRatios t y
        let numerator := R + Real.sqrt (R ^ 2 + 4 * m * (multiplier * (c - trial.2)))
        Real.sqrt ((trial.1 - target.1) ^ 2 + (trial.2 - target.2) ^ 2) ≤ numerator / (2 * m) ∧
        |t * x.1 - t * y.1| ≤ numerator / m ∧ |t * x.2 - t * y.2| ≤ numerator / m := by
  intro readCost β γ t hAlpha hBeta hGamma ht
  dsimp only [readCost]
  have hCurvature := joint_curvature_of_nonnegative_weights hAlpha hBeta hGamma
  have htClosed : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨_, _, hOptimal, _⟩ := weighted_outer_unique_transition hAlpha hBeta hGamma
  obtain ⟨y, ⟨hy, hyMin⟩, _⟩ := hOptimal t htClosed
  refine ⟨y, hy, hyMin, ?_⟩
  intro x hx multiplier R hMultiplier hResidual
  let trial := transformRatios t x
  let exact := transformRatios t y
  let c := depthCoordinate t
  let F := transformedCost α β γ
  let m := 81 * β / 32
  let r := Real.sqrt ((fderiv ℝ F trial (1, 0)) ^ 2 + (fderiv ℝ F trial (0, 1) + multiplier) ^ 2)
  let N := R + Real.sqrt (R ^ 2 + 4 * m * (multiplier * (c - trial.2)))
  let d := Real.sqrt ((trial.1 - exact.1) ^ 2 + (trial.2 - exact.2) ^ 2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : c ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hConvexC : Convex ℝ (depthTriangle c) := by
    rw [show depthTriangle c = depthTriangle 1 ∩ {z : ℝ × ℝ | z.2 ≤ c} by
      ext z
      change (0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ c) ↔
        (0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1) ∧ z.2 ≤ c
      exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.trans hc⟩, h.2.2⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩]
    exact hCurvature.1.inter (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear c)
  have hConvex := hCurvature.subset
    (fun _ h => ⟨h.1, h.2.1, h.2.2.trans hc⟩) hConvexC
  have hDiff (z : ℝ × ℝ) (hz : z ∈ depthTriangle c) : DifferentiableAt ℝ F z := by
    simpa only [Prod.mk.eta] using cost_differentiable (α := α) (β := β) (γ := γ)
      (a := z.1) (b := z.2) ⟨hz.1, hz.2.1⟩ (hz.2.2.trans hc)
  have hTrial : trial ∈ depthTriangle c := transformRatios_mem htClosed hx
  have hExact : exact ∈ depthTriangle c := transformRatios_mem htClosed hy
  have hMin : IsMinOn F (depthTriangle c) exact :=
    transformed_min_of_original hAlpha hBeta.le hGamma htClosed hy hyMin
  have hr : r ≤ R := hResidual
  have hSquare : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  have hd : d ≤ N / (2 * m) := by
    refine (capped_residual_bound hm hMultiplier hConvex hDiff hTrial hExact hMin).trans ?_
    exact div_le_div_of_nonneg_right
      (add_le_add hr (Real.sqrt_le_sqrt (add_le_add_left hSquare _))) (by positivity)

  have hScaled : 2 * d ≤ N / m := by
    have hD := (le_div_iff₀ (by positivity : 0 < 2 * m)).1 hd
    exact (le_div_iff₀ hm).2 (by linarith only [hD])
  have hFirst : |trial.1 - exact.1| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hSecond : |trial.2 - exact.2| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hPhysical {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      |physicalDepth a - physicalDepth b| ≤ 2 * |a - b| := by
    have hFactor : physicalDepth a - physicalDepth b = (a - b) * (2 - a - b) := by
      unfold physicalDepth
      ring
    rw [hFactor, abs_mul, abs_of_nonneg (by linarith [ha.2, hb.2] : 0 ≤ 2 - a - b)]
    calc
      _ ≤ |a - b| * 2 := mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.1]) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hUpper (z : ℝ × ℝ) (hz : z ∈ depthTriangle c) : z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 :=
    ⟨⟨hz.1.le, hz.2.1.le.trans (hz.2.2.trans hc)⟩, ⟨(hz.1.trans hz.2.1).le, hz.2.2.trans hc⟩⟩
  have hTrialBound := hUpper trial hTrial
  have hExactBound := hUpper exact hExact
  have hPFirst := (hPhysical hTrialBound.1 hExactBound.1).trans
    ((mul_le_mul_of_nonneg_left hFirst (by norm_num)).trans hScaled)
  have hPSecond := (hPhysical hTrialBound.2 hExactBound.2).trans
    ((mul_le_mul_of_nonneg_left hSecond (by norm_num)).trans hScaled)
  have hUnit (z : ℝ × ℝ) (hz : z ∈ legalRatios) : t * z.1 ≤ 1 ∧ t * z.2 ≤ 1 :=
    ⟨(mul_le_mul_of_nonneg_left hz.2.1.le ht.1.le).trans
      ((mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2.le),
      (mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2.le⟩
  have hxUnit := hUnit x hx
  have hyUnit := hUnit y hy
  change |physicalDepth (depthCoordinate (t * x.1)) - physicalDepth (depthCoordinate (t * y.1))| ≤ _ at hPFirst
  change |physicalDepth (depthCoordinate (t * x.2)) - physicalDepth (depthCoordinate (t * y.2))| ≤ _ at hPSecond
  rw [physicalDepth_depthCoordinate hxUnit.1, physicalDepth_depthCoordinate hyUnit.1] at hPFirst
  rw [physicalDepth_depthCoordinate hxUnit.2, physicalDepth_depthCoordinate hyUnit.2] at hPSecond
  exact ⟨hd, hPFirst, hPSecond⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedTrial
