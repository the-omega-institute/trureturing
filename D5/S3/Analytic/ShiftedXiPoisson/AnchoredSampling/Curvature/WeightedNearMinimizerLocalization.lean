/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedNearMinimizerLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedNearMinimizerLocalization
   mirror-E: none(waiver:noncomputational-analytic-limit)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.ZPow]
   utility: none
   digest: Near-minimizing normalized Hessians have a fourth-root depth gap and an anti-diagonal limiting direction. -/

import Mathlib.Analysis.Calculus.Deriv.ZPow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

/-! Localization of near-minimizing directional Hessians in the bounded cap-to-gap regime. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization

private theorem vanishing_mul_bounded {ι : Type*} {l : Filter ι} {r e : ι → ℝ}
    {B : ℝ} (hBound : ∀ᶠ x in l, r x ∈ Set.Icc 0 B) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun x => r x * e x) l (𝓝 0) := by
  have hUpper : Tendsto (fun x => B * |e x|) l (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using he.abs.const_mul B
  have hLower : Tendsto (fun x => -(B * |e x|)) l (𝓝 0) := by
    simpa only [neg_zero] using hUpper.neg
  have hNorm : ∀ᶠ x in l, |r x * e x| ≤ B * |e x| := by
    filter_upwards [hBound] with x hx
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    (hNorm.mono fun _ hx => (abs_le.mp hx).1)
    (hNorm.mono fun _ hx => (abs_le.mp hx).2)

private theorem near_minimum_transfer {ι : Type*} {l : Filter ι}
    {actual model finiteBest zeroBest cap scale : ι → ℝ} {B k : ℝ}
    (hScale : ∀ᶠ x in l, 0 < cap x ∧ 0 < scale x ∧ cap x / scale x ≤ B)
    (hPoint : Tendsto (fun x => (actual x - model x) / cap x) l (𝓝 k))
    (hBest : Tendsto (fun x => (finiteBest x - zeroBest x) / cap x) l (𝓝 k)) :
    Tendsto (fun x => (actual x - finiteBest x) / scale x) l (𝓝 0) ↔
      Tendsto (fun x => (model x - zeroBest x) / scale x) l (𝓝 0) := by
  have hDiff := hBest.sub hPoint
  rw [sub_self] at hDiff
  have hProd := vanishing_mul_bounded
    (hScale.mono fun x hx => ⟨div_nonneg hx.1.le hx.2.1.le, hx.2.2⟩) hDiff
  constructor
  · intro hOpt
    have hSum := hOpt.add hProd
    rw [add_zero] at hSum
    refine hSum.congr' ?_
    filter_upwards [hScale] with x hx
    field_simp [hx.1.ne', hx.2.1.ne']
    ring
  · intro hOpt
    have hSub := hOpt.sub hProd
    rw [sub_zero] at hSub
    refine hSub.congr' ?_
    filter_upwards [hScale] with x hx
    field_simp [hx.1.ne', hx.2.1.ne']
    ring

private theorem stable_profile {ι : Type*} {l : Filter ι}
    {r q s value lowerError : ι → ℝ} {r₀ hi : ℝ} (h₀ : 0 < r₀)
    (hBalance : (4 : ℝ) = 10*r₀^4/3)
    (hDom : ∀ᶠ x in l, 0 < r x ∧ r x ≤ hi ∧ 0 < s x)
    (hError : Tendsto lowerError l (𝓝 0))
    (hValue : Tendsto value l (𝓝 (10*r₀+4/r₀^3)))
    (hLower : ∀ᶠ x in l,
      10*r x + 4/(r x)^3 + 2*(q x)^2/s x - lowerError x ≤ value x) :
    Tendsto r l (𝓝 r₀) ∧ Tendsto (fun x => (q x)^2/s x) l (𝓝 0) := by
  let excess := fun x => value x - (10*r₀+4/r₀^3) + lowerError x
  have hExcess : Tendsto excess l (𝓝 0) := by
    have h := (hValue.sub_const (10*r₀+4/r₀^3)).add hError
    change Tendsto excess l (𝓝 ((10*r₀+4/r₀^3) - (10*r₀+4/r₀^3) + 0)) at h
    rw [sub_self, add_zero] at h
    exact h
  have hTerms : ∀ᶠ x in l,
      10*(r x-r₀)^2 / max 1 hi + 2*((q x)^2/s x) ≤ excess x := by
    filter_upwards [hDom,hLower] with x hD hL
    have hr : 0 < r x := hD.1
    have hBound := invCube_profile_quadratic_gap
      (show (0:ℝ) < 10 by norm_num) h₀ hr (hD.2.1.trans (le_max_right 1 hi)) hBalance
    rw [mul_div_assoc] at hL
    linarith only [hBound, hL]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hMax : 0 < max (1:ℝ) hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hSmall := hExcess.eventually_lt_const (by positivity : 0 < 10*δ^2/max 1 hi)
    filter_upwards [hDom,hTerms,hSmall] with x hD hT hS
    have hQ : 0 ≤ 2*((q x)^2/s x) := by have := hD.2.2; positivity
    have hSq : (r x-r₀)^2 < δ^2 := by
      have hL : 10*(r x-r₀)^2/max 1 hi < 10*δ^2/max 1 hi := by
        linarith only [hQ,hT,hS]
      exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 10)).mp
        ((div_lt_div_iff_of_pos_right hMax).mp hL)
    simpa [Real.dist_eq, abs_of_pos hδ] using sq_lt_sq.mp hSq
  · have hUpper := hExcess.div_const 2
    rw [zero_div] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · filter_upwards [hDom] with x hx
      have := hx.2.2
      positivity
    · filter_upwards [hTerms] with x hT
      have hR : 0 ≤ 10*(r x-r₀)^2 / max 1 hi := by positivity
      linarith only [hT,hR]


private theorem rotated_retains_transverse {a b d p q s : ℝ} (hSeparation : 4 ≤ d-a)
    (hUnit : p^2+q^2 = 1) :
    a + 2*q^2 - (s*b)^2/2 ≤ a*p^2 + 2*s*b*p*q + d*q^2 := by
  have hGap := mul_le_mul_of_nonneg_right hSeparation (sq_nonneg q)
  have hp : p^2 ≤ 1 := by linarith only [hUnit, sq_nonneg q]
  have hCross : (s*b)^2*p^2 ≤ (s*b)^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg (s*b))
  have hSquare := sq_nonneg (q + s*b*p/2)
  calc
    _ ≤ a*(p^2+q^2) + (d-a)*q^2 + 2*s*b*p*q := by
      rw [hUnit, mul_one]
      nlinarith only [hGap,hCross,hSquare]
    _ = _ := by ring

private theorem near_minimizing_edge_profile {ι : Type*} {l : Filter ι}
    {s gap : ι → ℝ} {d : ι → ℝ × ℝ}
    (hs : Tendsto s l (𝓝[>] 0))
    (hDomain : ∀ᶠ x in l, gap x ∈ Ioo 0 1 ∧ (d x).1^2 + (d x).2^2 = 1)
    (hValue : Tendsto (fun x => (weakOuterEdge (gap x) (s x) (d x) - 4) / s x) l
      (𝓝 ((40/3) * Real.sqrt (Real.sqrt (6/5 : ℝ))))) :
    let r₀ := Real.sqrt (Real.sqrt (6/5 : ℝ))
    Tendsto (fun x => gap x / s x) l (𝓝 r₀) ∧
      Tendsto (fun x => ((d x).1+(d x).2)^2/s x) l (𝓝 0) := by
  intro r₀
  let value := fun x => (weakOuterEdge (gap x) (s x) (d x) - 4) / s x
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hBalance : (4 : ℝ) = 10*r₀^4/3 := by
    have hFour : r₀^4 = 6/5 := fourthRoot_pow_four (by norm_num)
    rw [hFour]
    norm_num
  have hMin : 10*r₀+4/r₀^3 = (40/3)*r₀ := by
    calc
      10*r₀+4/r₀^3 = 10*r₀+(10*r₀^4/3)/r₀^3 := by rw [← hBalance]
      _ = _ := by field_simp [hr₀.ne']; ring
  let U := (40/3)*r₀+1
  have hU : 0 < U := by dsimp [U]; positivity
  have hVal : Tendsto value l (𝓝 ((40/3)*r₀)) := hValue
  have hS := hs.mono_right nhdsWithin_le_nhds
  have hPos : ∀ᶠ x in l, 0 < s x := hs.eventually self_mem_nhdsWithin
  have hUp : ∀ᶠ x in l, weakOuterEdge (gap x) (s x) (d x) ≤ 4+U*s x := by
    have h := hVal.eventually_lt_const (show (40/3)*r₀ < U by dsimp [U]; linarith)
    filter_upwards [hPos,h] with x hx h
    have hCross := (div_lt_iff₀ hx).mp h
    linarith only [hCross]
  let lo := min 1 (4/(3*U))
  let hi := 3*U/10
  have hLo : 0 < lo := lt_min (by norm_num) (by positivity)
  have hLoc : ∀ᶠ x in l, gap x/s x ∈ Icc lo hi := by
    have hSmall := (hS.const_mul U).eventually_lt_const (by simpa only [mul_zero] using (by norm_num : (0:ℝ) < 4))
    filter_upwards [hPos,hDomain,hUp,hSmall] with x hx hD hUp hSmall
    have hExcess : ((d x).1+(d x).2)^2 ≤ 2 := by
      nlinarith only [hD.2, sq_nonneg ((d x).1-(d x).2)]
    have ⟨hHi,hLow,_⟩ := localized_relative_gap hx hD.1.1
      (sq_nonneg ((d x).1+(d x).2)) hExcess hU hSmall.le
      (weakOuterEdge_floor hD.1 hD.2) hUp
    refine ⟨?_,hHi⟩
    by_cases hOne : gap x/s x ≤ 1
    · have hR : 0 < gap x/s x := div_pos hD.1.1 hx
      have hCube : (gap x/s x)^3 ≤ gap x/s x := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hR.le hOne (n := 2)) hR.le
      exact (min_le_right ..).trans (hLow.trans hCube)
    · exact (min_le_left ..).trans (le_of_not_ge hOne)
  let r := fun x => gap x/s x
  let q := fun x => (rotateDirection (d x)).2
  let B := 92*hi+2/lo^2+3/lo
  have hLower : ∀ᶠ x in l, 10*r x + 4/(r x)^3 + 2*(q x)^2/s x - (B^2/2)*s x ≤ value x := by
    filter_upwards [hDomain,hLoc,hs.eventually (rotated_bounds_eventually (hi := hi) hLo)]
      with x hD hR hS
    obtain ⟨hPos,hOne,hBounds⟩ := hS
    obtain ⟨hHalf,hSeparation⟩ := hBounds _ hR
    have hRpos := hLo.trans_le hR.1
    have hDen : 1 - r x*s x ≠ 0 := by
      have hGapEq : r x*s x = gap x := div_mul_cancel₀ _ hPos.ne'
      rw [hGapEq]
      exact (sub_pos.mpr hD.1.2).ne'
    have hEq := weakOuterEdge_eq_rotatedDirection hRpos.ne' hPos.ne' hDen (d x)
    rw [show r x*s x = gap x from div_mul_cancel₀ _ hPos.ne'] at hEq
    have hScaled := rescaledHessian_compact_profile_bounds hLo hR hPos hOne hHalf
    let x₀ := (1-r x*s x)⁻¹
    have hDenPos : 0 < 1-r x*s x := by linarith only [hHalf]
    have hx₀ : 1 ≤ x₀ := (one_le_inv₀ hDenPos).mpr (by linarith only [mul_pos hRpos hPos])
    let a := 4+s x*scaledAnchorTrial (r x) (s x)
    let b := scaledMixedOffDiagonal (r x) (s x)
    let D := a+(4*x₀^3+4*x₀^2-s x*(4/(r x)^3+4*s x/(r x)^2))
    have hGap : 4 ≤ D-a := by
      have h₂ : 1 ≤ x₀^2 := one_le_pow₀ hx₀
      have h₃ : 1 ≤ x₀^3 := one_le_pow₀ hx₀
      dsimp [D]
      linarith only [hSeparation,h₂,h₃]
    have hRayleigh := rotated_retains_transverse (s := s x) (b := b) hGap (rotateDirection_unit hD.2)
    have hb : b^2 ≤ B^2 := by
      have hB : 0 ≤ B := by
        have := hRpos.trans_le hR.2
        dsimp [B]
        positivity
      exact sq_le_sq.mpr (by simpa [b,B,abs_of_nonneg hB] using hScaled.2)
    have hRayleigh' : a + 2*(q x)^2 - (s x*b)^2/2 ≤ weakOuterEdge (gap x) (s x) (d x) :=
      (show a + 2*(q x)^2 - (s x*b)^2/2 ≤
          mixedRotatedForm (r x) (s x) (rotateDirection (d x)).1 (rotateDirection (d x)).2 by
        simpa only [mixedRotatedForm, a, b, D, x₀, mul_assoc] using hRayleigh).trans_eq hEq.symm
    apply (le_div_iff₀ hPos).mpr
    have hClear : (10*r x+4/(r x)^3+2*(q x)^2/s x-(B^2/2)*s x)*s x =
        s x*(10*r x+4/(r x)^3)+2*(q x)^2-(s x)^2*B^2/2 := by
      field_simp [hPos.ne']
    rw [hClear]
    have hTrial := mul_le_mul_of_nonneg_left hScaled.1.1 hPos.le
    have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg (s x))
    dsimp [a] at hRayleigh'
    nlinarith only [hTrial,hb',hRayleigh']
  obtain ⟨hR,hQ⟩ := stable_profile hr₀ hBalance
    (hLoc.and hPos |>.mono fun x hx => ⟨hLo.trans_le hx.1.1,hx.1.2,hx.2⟩)
    (by simpa only [mul_zero] using hS.const_mul (B^2/2))
    (hMin ▸ hVal) hLower
  refine ⟨hR, ?_⟩
  have hh := hQ.const_mul 2
  rw [mul_zero] at hh
  refine hh.congr (fun x => ?_)
  change 2 * (((Real.sqrt 2/2)*((d x).1+(d x).2))^2/s x) = _
  rw [mul_pow, edgeRotation_square]
  ring

private theorem edge_profile_from_geometry {ι : Type*} {l : Filter ι}
    {s gap : ι → ℝ} {d : ι → ℝ × ℝ}
    (hs : Tendsto s l (𝓝[>] 0))
    (hDomain : ∀ᶠ x in l, gap x ∈ Ioo 0 1 ∧ (d x).1^2 + (d x).2^2 = 1)
    (hR : Tendsto (fun x => gap x/s x) l (𝓝 r₀))
    (hDir : Tendsto (fun x => ((d x).1+(d x).2)^2/s x) l (𝓝 0)) :
    Tendsto (fun x => (weakOuterEdge (gap x) (s x) (d x) - 4)/s x)
      l (𝓝 ((40/3)*r₀)) := by
  let r := fun x => gap x/s x
  let p := fun x => (rotateDirection (d x)).1
  let q := fun x => (rotateDirection (d x)).2
  let z := fun x => (1-r x*s x)⁻¹
  have hS := hs.mono_right nhdsWithin_le_nhds
  have hPos : ∀ᶠ x in l, 0 < s x := hs.eventually self_mem_nhdsWithin
  have hu : ∀ᶠ x in l, p x^2+q x^2 = 1 := hDomain.mono fun _ hx => rotateDirection_unit hx.2
  have hr₀ : 0 < r₀ := fourthRoot_pos (by norm_num)
  have hz : Tendsto z l (𝓝 1) := by
    simpa [z] using ((hR.mul hS).const_sub 1).inv₀ (by simp : 1-r₀*0 ≠ 0)
  have hA : Tendsto (fun x => scaledAnchorTrial (r x) (s x)) l (𝓝 ((40/3)*r₀)) := by
    have h := ((hR.mul hz).mul
        (((((hz.pow 3).const_mul 3).add ((hz.pow 2).const_mul 2)).add hz).add_const 4)).add
      ((((tendsto_const_nhds (x := (4:ℝ))).div (hR.pow 3) (pow_ne_zero _ hr₀.ne')).add
        ((hS.const_mul 4).div (hR.pow 2) (pow_ne_zero _ hr₀.ne'))).add
        (((hS.pow 2).const_mul 3).div hR hr₀.ne'))
    have hFour : r₀^4 = (6:ℝ)/5 := fourthRoot_pow_four (by norm_num)
    have hMin : 10*r₀+4/r₀^3 = (40/3)*r₀ := by
      field_simp [hr₀.ne']
      nlinarith only [hFour]
    convert h using 1
    · funext x
      rfl
    · congr 1
      calc
        (40/3)*r₀ = 10*r₀+4/r₀^3 := hMin.symm
        _ = _ := by ring
  have hB : Tendsto (fun x => scaledMixedOffDiagonal (r x) (s x)) l (𝓝 (10*r₀)) := by
    have h := ((hR.mul hz).mul
      ((((hz.pow 3).const_mul 3).add ((hz.pow 2).const_mul 4)).add (hz.const_mul 3))).sub
      (hS.mul (((tendsto_const_nhds (x := (2:ℝ))).div (hR.pow 2) (pow_ne_zero _ hr₀.ne')).add
        ((hS.const_mul 3).div hR hr₀.ne')))
    simpa [scaledMixedOffDiagonal, z, show r₀ * (3 + 4 + 3) = 10*r₀ by ring] using h
  have hD : Tendsto (fun x => 4*z x^3 + 4*z x^2 - s x*(4/(r x)^3+4*s x/(r x)^2))
      l (𝓝 8) := by
    have h := (((hz.pow 3).const_mul 4).add ((hz.pow 2).const_mul 4)).sub
      (hS.mul (((tendsto_const_nhds (x := (4:ℝ))).div (hR.pow 3) (pow_ne_zero _ hr₀.ne')).add
        ((hS.const_mul 4).div (hR.pow 2) (pow_ne_zero _ hr₀.ne'))))
    norm_num at h
    exact h
  have hQ : Tendsto (fun x => (q x)^2/s x) l (𝓝 0) := by
    have h := hDir.const_mul (1/2:ℝ)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    change (1/2)*(((d x).1+(d x).2)^2/s x) =
      ((Real.sqrt 2/2)*((d x).1+(d x).2))^2/s x
    rw [mul_pow, edgeRotation_square]
    ring
  have hQsq : Tendsto (fun x => (q x)^2) l (𝓝 0) := by
    have h := hQ.mul hS
    rw [mul_zero] at h
    exact h.congr' (hPos.mono fun x hx => div_mul_cancel₀ _ hx.ne')
  have hAbs : Tendsto (fun x => |q x|) l (𝓝 0) := by
    have hh : Tendsto (fun x => Real.sqrt ((q x)^2)) l (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hQsq
    simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hh
  have hPQ : Tendsto (fun x => p x*q x) l (𝓝 0) := by
    have hBound : ∀ᶠ x in l, |p x*q x| ≤ |q x| := by
      filter_upwards [hu] with x hx
      have hp : |p x| ≤ 1 := by
        have hSq : (p x)^2 ≤ (1:ℝ)^2 := by nlinarith only [hx, sq_nonneg (q x)]
        simpa only [abs_one] using sq_le_sq.mp hSq
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hAbs.neg) hAbs
      (hBound.mono fun _ h => (abs_le.mp h).1) (hBound.mono fun _ h => (abs_le.mp h).2)
  have h := (hA.add ((hB.mul hPQ).const_mul 2)).add (hD.mul hQ)
  rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hDomain,hPos,hu] with x hDom hs hu
  have hr : 0 < r x := div_pos hDom.1.1 hs
  have hGap : r x*s x = gap x := div_mul_cancel₀ _ hs.ne'
  have hd : 1-r x*s x ≠ 0 := by rw [hGap]; exact (sub_pos.mpr hDom.1.2).ne'
  have hEq := weakOuterEdge_eq_rotatedDirection hr.ne' hs.ne' hd (d x)
  rw [hGap] at hEq
  change weakOuterEdge (gap x) (s x) (d x) = mixedRotatedForm (r x) (s x) (p x) (q x) at hEq
  rw [hEq]
  dsimp only [mixedRotatedForm, z]
  generalize scaledAnchorTrial (r x) (s x) = A
  generalize scaledMixedOffDiagonal (r x) (s x) = B
  generalize 4*((1-r x*s x)⁻¹)^3 + 4*((1-r x*s x)⁻¹)^2 -
    s x*(4/(r x)^3+4*s x/(r x)^2) = D
  field_simp [hs.ne']
  linear_combination -(4 + s x*A) * hu

private theorem near_minimizing_weak_hessian_edge {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hη : Tendsto η l (𝓝[>] 0))
    (hp : ∀ᶠ x in l, p x ∈ capEdgeUnitDirections) :
    let s := fun x => Real.sqrt (Real.sqrt (η x))
    let r₀ := Real.sqrt (Real.sqrt (6/5 : ℝ))
    Tendsto (fun x => (lineHessian (limitingCost 1 0 (η x)) (p x).1 (p x).2 - 4) / s x)
      l (𝓝 ((40/3)*r₀)) ↔
      (Tendsto (fun x => (1-(p x).1.1)/s x) l (𝓝 r₀) ∧
      Tendsto (fun x => ((p x).2.1+(p x).2.2)^2/s x) l (𝓝 0)) := by
  intro s r₀
  have hS : Tendsto s l (𝓝[>] 0) := fourthRoot_tendsto.comp hη
  have hPos : ∀ᶠ x in l, 0 < η x := hη.eventually self_mem_nhdsWithin
  have hDom : ∀ᶠ x in l, 1-(p x).1.1 ∈ Ioo 0 1 ∧ (p x).2.1^2+(p x).2.2^2 = 1 := by
    filter_upwards [hp] with x hx
    have hV : (p x).1.2 = 1 := hx.2
    have hU : 0 < (p x).1.1 := hx.1.1.1
    have hUV := hx.1.1.2.1
    rw [hV] at hUV
    exact ⟨⟨sub_pos.mpr hUV, sub_lt_self _ hU⟩,hx.1.2⟩
  have hEq : ∀ᶠ x in l, lineHessian (limitingCost 1 0 (η x)) (p x).1 (p x).2 =
      weakOuterEdge (1-(p x).1.1) (s x) (p x).2 := by
    filter_upwards [hp,hDom,hPos] with x hx hD hηx
    have hEq := weakOuterEdge_matches_hessian (α := 1) (s := s x) hD.1 (p x).2
    have hRoot : (s x)^4 = η x := fourthRoot_pow_four hηx.le
    rw [one_mul, hRoot, one_mul] at hEq
    have hU : (1-(1-(p x).1.1), (1:ℝ)) = (p x).1 := by
      exact Prod.ext (by ring) hx.2.symm
    change lineHessian (normalizeCost 1 0 (η x) 0) (1-(1-(p x).1.1),1) (p x).2 =
      weakOuterEdge (1-(p x).1.1) (s x) (p x).2 at hEq
    rw [hU, ← limitingHessian_eq hx.1.1] at hEq
    exact hEq
  have hEither : (fun x => (lineHessian (limitingCost 1 0 (η x)) (p x).1 (p x).2-4)/s x)
      =ᶠ[l] (fun x => (weakOuterEdge (1-(p x).1.1) (s x) (p x).2-4)/s x) :=
    hEq.mono fun x hx => congrArg (fun y => (y-4)/s x) hx
  exact ⟨fun h => near_minimizing_edge_profile hS hDom (h.congr' hEither),
    fun h => (edge_profile_from_geometry hS hDom h.1 h.2).congr' hEither.symm⟩

private theorem transfer_finite_cap_family {a : ℝ} (ha : 0 < a)
    (t cap : ℝ → ℝ) (p : ℝ → Sample)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e)
    (hCap : Tendsto cap (𝓝[>] 0) (𝓝 0))
    (hP : ∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections)
    (hB : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e / fourthRoot e ≤ B) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e => lineHessian (normalizeCost a (b e) (g e) (cap e)) (p e).1 (p e).2
    let G := fun e => hess a (b e) (g e) (p e)
    let L := fun e => sInf (hess a (b e) (g e) '' cappedUnitDirections)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    (Tendsto (fun e => (F e-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∨
      (Tendsto G (𝓝[>] 0) (𝓝 (4*a)) ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, (1:ℝ)/3 ≤ (p e).1.1)) →
    (Tendsto (fun e => (F e-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun e => (G e-L e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)) := by
  intro b g F G L M hLocal
  let l := 𝓝[>] (0:ℝ)
  have hPos : ∀ᶠ e : ℝ in l, 0 < e := self_mem_nhdsWithin
  have hRoot : ∀ᶠ e : ℝ in l, 0 < fourthRoot e :=
    hPos.mono fun _ h => fourthRoot_pos h
  have hs : Tendsto fourthRoot l (𝓝 0) := by
    simpa [fourthRoot] using fourthRoot_cont.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) l (𝓝 0))
  have hβ : Tendsto b l (𝓝 0) := by
    have h := (effective_weight_ratio hT).1.const_mul a
    rw [mul_zero] at h
    refine h.congr (fun e => ?_)
    dsimp [b]
    ring
  have hW : ∀ᶠ e : ℝ in l, 0 ≤ b e ∧ 0 ≤ g e ∧ 0 < b e + g e := by
    filter_upwards [hPos,hT] with e he ht
    have hb : 0 ≤ b e := mul_nonneg (mul_nonneg ha.le he.le) ht.1
    have hg : 0 ≤ g e := mul_nonneg (mul_nonneg ha.le he.le) (sub_nonneg.mpr ht.2)
    have hSum : b e + g e = a*e := by dsimp [b,g]; ring
    exact ⟨hb,hg,by rw [hSum]; exact mul_pos ha he⟩
  obtain ⟨hLV,hCapV⟩ := joint_curvature_limit ha t cap hT hC hCap
  change Tendsto (fun e => (L e/a - 4) / fourthRoot e) l (𝓝 ((40/3)*r₀)) at hLV
  change Tendsto (fun e => (M e-L e)/(a*cap e)) l (𝓝 (1/2)) at hCapV
  have hL4 : Tendsto L l (𝓝 (4*a)) := by
    have h := (((hLV.mul hs).add_const 4).mul_const a)
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hRoot] with e he
    field_simp [ha.ne', he.ne']
    ring
  have hCapV' : Tendsto (fun e => (M e-L e)/cap e) l (𝓝 (a/2)) := by
    have h := hCapV.mul_const a
    rw [show 1/2*a = a/2 by ring] at h
    refine h.congr' ?_
    filter_upwards [hC] with e he
    field_simp [ha.ne',he.ne']
  have hM4 : Tendsto M l (𝓝 (4*a)) := by
    have h := (hCapV'.mul hCap).add hL4
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hC] with e he
    rw [div_mul_cancel₀ _ he.ne', sub_add_cancel]
  have hSmall : ∀ᶠ e : ℝ in l, cap e ∈ Ioc (0:ℝ) (1/2) := by
    have hc := hCap.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [hC,hc] with e he hle using ⟨he,hle⟩
  have ⟨hF4,hDepth⟩ : Tendsto F l (𝓝 (4*a)) ∧ ∀ᶠ e in l, (1:ℝ)/3 ≤ (p e).1.1 := by
    rcases hLocal with hNear | ⟨hG,hDepth⟩
    · have hF4 : Tendsto F l (𝓝 (4*a)) := by
        have h := (hNear.mul hs).add hM4
        rw [zero_mul, zero_add] at h
        refine h.congr' ?_
        filter_upwards [hRoot] with e he
        rw [div_mul_cancel₀ _ he.ne', sub_add_cancel]
      refine ⟨hF4, ?_⟩
      have hF5 := hF4.eventually (Iic_mem_nhds (show 4*a < 5*a by linarith))
      filter_upwards [hW,hSmall,hP,hF5] with e hw hc hp hf
      have hFloor := (finite_cap_anchor_floor ha hw.1 hw.2.1 hw.2.2 hc hp.1 hp.2).trans hf
      exact depth_one_third_of_floor ha hp.1 hFloor
    · refine ⟨finite_cap_trial_tendsto ha hβ hCap hG ?_, hDepth⟩
      filter_upwards [hW,hSmall,hP,hDepth] with e hw hc hp hd
      exact ⟨hw.1,hw.2.1,⟨hc.1.le,hc.2⟩,hp,hd⟩
  have hDom : ∀ᶠ e : ℝ in l, 0 ≤ b e ∧ 0 ≤ g e ∧ cap e ∈ Icc 0 (1/2) ∧
      0 < cap e ∧ p e ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ (p e).1.1 := by
    filter_upwards [hW,hSmall,hP,hDepth] with e hw hc hp hd
    exact ⟨hw.1,hw.2.1,⟨hc.1.le,hc.2⟩,hc.1,hp,hd⟩
  have hRatio : Tendsto (fun e => cap e / cap e) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hC.mono fun _ he => (div_self he.ne').symm)
  have hShift := cap_perturbation_on_localized_family ha hβ hCap hF4 hRatio hDom
    (Eventually.of_forall fun _ => le_rfl)
  rw [one_mul] at hShift
  obtain ⟨B,hB⟩ := hB
  exact near_minimum_transfer (B := B) (by
    filter_upwards [hC,hRoot,hB] with e hc hs hb using ⟨hc,hs,hb⟩) hShift hCapV'


private theorem projected_hessian_between {a b g L : ℝ} (hL : 0 ≤ L) {p : Sample}
    (hp : p ∈ cappedUnitDirections)
    (hFloor : ∀ q ∈ capEdgeUnitDirections, L ≤ hess a b g q) :
    let q : Sample := ((p.1.1/p.1.2,1), p.2)
    q ∈ capEdgeUnitDirections ∧ L ≤ hess a b g q ∧ hess a b g q ≤ hess a b g p := by
  intro q
  have hv := hp.1.1.trans hp.1.2.1
  have hz : q.1 ∈ depthTriangle 1 :=
    ⟨div_pos hp.1.1 hv, (div_lt_one hv).mpr hp.1.2.1, le_rfl⟩
  have hq : q ∈ capEdgeUnitDirections := ⟨⟨hz,hp.2⟩,rfl⟩
  have hScale : p.1.2 • q.1 = p.1 := by
    ext <;> simp [q, mul_div_cancel₀, hv.ne']
  have hEq := normalizeCost_zero_hessian_scale a b g hv hz p.2
  rw [hScale, ← limitingHessian_eq hp.1, ← limitingHessian_eq hz] at hEq
  have lower := hFloor q hq
  have hFactor : 1 ≤ (p.1.2 ^ 5)⁻¹ :=
    (one_le_inv₀ (pow_pos hv 5)).mpr (pow_le_one₀ hv.le hp.1.2.2)
  refine ⟨hq,lower,?_⟩
  change hess a b g q ≤ lineHessian (limitingCost a b g) p.1 p.2
  rw [hEq]
  exact le_mul_of_one_le_left (hL.trans lower) hFactor

private theorem radial_deficit_bound {a b g M : ℝ} (hM : 0 ≤ M) {z d : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (hd : euclideanSquare d = 1)
    (hLower : ∀ p ∈ capEdgeUnitDirections, M ≤ lineHessian (limitingCost a b g) p.1 p.2) :
    M*(1-z.2) ≤ lineHessian (limitingCost a b g) z d - M := by
  have hv := hz.1.trans hz.2.1
  let w := (z.1/z.2, (1:ℝ))
  have hw : w ∈ depthTriangle 1 := ⟨div_pos hz.1 hv, (div_lt_one hv).mpr hz.2.1, le_rfl⟩
  have hwEq : z.2 • w = z := by
    ext <;> simp [w, mul_div_cancel₀, hv.ne']
  have hEq := normalizeCost_zero_hessian_scale a b g hv hw d
  rw [hwEq, ← limitingHessian_eq hz, ← limitingHessian_eq hw] at hEq
  have hTrial := hLower (w,d) ⟨⟨hw,hd⟩,rfl⟩
  have hInv : z.2^5 ≤ z.2 := by
    calc
      _ = z.2 * z.2^4 := by ring
      _ ≤ z.2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hv.le hz.2.2) hv.le
      _ = _ := mul_one _
  have hScaled : M ≤ z.2^5 * lineHessian (limitingCost a b g) z d := by
    rw [hEq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hv.ne'), one_mul]
    exact hTrial
  have hh : 0 ≤ lineHessian (limitingCost a b g) z d :=
    nonneg_of_mul_nonneg_right (hM.trans hScaled) (pow_pos hv _)
  have hL := hScaled.trans (mul_le_mul_of_nonneg_right hInv hh)
  have hMH : M ≤ lineHessian (limitingCost a b g) z d :=
    hL.trans (mul_le_of_le_one_left hh hz.2.2)
  have hAbs := mul_le_mul_of_nonneg_right hMH (sub_nonneg.mpr hz.2.2)
  nlinarith only [hL,hAbs]


private theorem radial_deficit_tendsto {I : Type*} {l : Filter I} {a b g M s : I → ℝ}
    {p : I → (ℝ × ℝ) × (ℝ × ℝ)} {m : ℝ} (hm : 0 < m)
    (hM : Tendsto M l (𝓝 m))
    (hFam : ∀ᶠ t in l, 0 < s t ∧ p t ∈ cappedUnitDirections ∧
      ∀ q ∈ capEdgeUnitDirections, M t ≤ lineHessian (limitingCost (a t) (b t) (g t)) q.1 q.2)
    (hErr : Tendsto (fun t => (lineHessian (limitingCost (a t) (b t) (g t)) (p t).1 (p t).2 -
      M t) / s t) l (𝓝 0)) :
    Tendsto (fun t => (1-(p t).1.2)/s t) l (𝓝 0) := by
  have hPos := hM.eventually (Ioi_mem_nhds hm)
  have hUpper := hErr.div hM hm.ne'
  rw [zero_div] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hFam] with t ht
    exact div_nonneg (sub_nonneg.mpr ht.2.1.1.2.2) ht.1.le
  · filter_upwards [hFam,hPos] with t ht hMt
    have hMp : 0 < M t := hMt
    have hB := radial_deficit_bound hMp.le ht.2.1.1 ht.2.1.2 ht.2.2
    have hD := (div_le_div_of_nonneg_right hB ht.1.le)
    apply (le_div_iff₀ hMp).mpr
    convert hD using 1
    ring

private theorem joint_near_minimizer_localization {a : ℝ} (ha : 0 < a)
    (t cap : ℝ → ℝ) (p : ℝ → Sample)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e)
    (hCap : Tendsto cap (𝓝[>] 0) (𝓝 0))
    (hP : ∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections)
    (hB : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e / fourthRoot e ≤ B) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e => lineHessian (normalizeCost a (b e) (g e) (cap e)) (p e).1 (p e).2
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    Tendsto (fun e => (F e-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun e => ((p e).1.2-(p e).1.1)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) ∧
    Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0) := by
  intro b g F M hNear
  let l := 𝓝[>] (0:ℝ)
  let L := fun e => sInf (hess a (b e) (g e) '' cappedUnitDirections)
  let η := fun e => e/(1+e*t e)
  let s := fun e => fourthRoot (η e)
  let w := fun e => 1+e*t e
  let q : ℝ → Sample := fun e => (((p e).1.1/(p e).1.2,1), (p e).2)
  let Z := fun e => hess a (b e) (g e) (q e)
  have hErr := (transfer_finite_cap_family ha t cap p hT hC hCap hP hB (Or.inl hNear)).mp hNear
  have hE : ∀ᶠ e : ℝ in l, 0 < e := self_mem_nhdsWithin
  have hS : ∀ᶠ e : ℝ in l, 0 < fourthRoot e :=
    hE.mono fun _ h => fourthRoot_pos h
  have hs : Tendsto fourthRoot l (𝓝 0) := by
    simpa [fourthRoot] using (fourthRoot_cont.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) l (𝓝 0)))
  have hη : Tendsto η l (𝓝[>] 0) := (effective_weight_ratio hT).2
  have heff : ∀ᶠ e in l, 0 < η e := hη.eventually self_mem_nhdsWithin
  have hw : Tendsto w l (𝓝 1) := by
    simpa only [add_zero] using (effective_weight_ratio hT).1.const_add 1
  have hRatio : Tendsto (fun e => s e / fourthRoot e) l (𝓝 1) := (effective_weight_scale hT).1
  have hLV := (joint_curvature_limit ha t cap hT hC hCap).1
  change Tendsto (fun e => (L e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) at hLV
  have hL : Tendsto L l (𝓝 (4*a)) := by
    have h := (((hLV.mul hs).add_const 4).mul_const a)
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hS] with e he
    field_simp [ha.ne', he.ne']
    ring
  obtain ⟨K,hK,_⟩ := weak_gap_application ha t hT
  have hF : ∀ᶠ e in l, ∀ q ∈ capEdgeUnitDirections, L e ≤ hess a (b e) (g e) q := by
    filter_upwards [hE,hT] with e he ht
    obtain ⟨hEdge,hBelow⟩ := hK e he ht
    have hLeast : IsLeast (hess a (b e) (g e) '' cappedUnitDirections) (K e) := by
      obtain ⟨y,hy,hEq⟩ := hEdge.1
      refine ⟨⟨y,hy.1,hEq⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rcases lt_or_eq_of_le hz.1.2.2 with hlt | heq
      · exact (hBelow z hz hlt).le
      · exact hEdge.2 ⟨z,⟨hz,heq⟩,rfl⟩
    intro q hq
    change sInf (hess a (b e) (g e) '' cappedUnitDirections) ≤ _
    exact hLeast.csInf_eq.trans_le (hEdge.2 ⟨q,hq,rfl⟩)
  have hProj : ∀ᶠ e in l, q e ∈ capEdgeUnitDirections ∧ L e ≤ Z e ∧ Z e ≤ hess a (b e) (g e) (p e) := by
    filter_upwards [hP, hF, hL.eventually (Ioi_mem_nhds (by positivity : 0 < 4*a))]
      with e hp hF hL
    exact projected_hessian_between (le_of_lt hL) hp hF
  have hErrQ : Tendsto (fun e => (Z e-L e)/fourthRoot e) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr ?_ ?_
    · filter_upwards [hS,hProj] with e hs hq
      exact div_nonneg (sub_nonneg.mpr hq.2.1) hs.le
    · filter_upwards [hS,hProj] with e hs hq
      exact div_le_div_of_nonneg_right (sub_le_sub_right hq.2.2 _) hs.le
  have hRad := radial_deficit_tendsto (show 0 < 4*a by positivity) hL (by
    filter_upwards [hS,hP,hF] with e hs hp hF using ⟨hs,hp,hF⟩) hErr
  have hV : Tendsto (fun e => (p e).1.2) l (𝓝 1) := by
    have h := (hRad.mul hs).const_sub 1
    rw [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hS] with e hs
    rw [div_mul_cancel₀ _ hs.ne', sub_sub_cancel]
  have hZ : Tendsto (fun e => (Z e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) := by
    have h := (hErrQ.div_const a).add hLV
    rw [zero_div, zero_add] at h
    refine h.congr (fun e => ?_)
    ring
  have hEdgeVal : Tendsto (fun e => (hess 1 0 (η e) (q e) - 4)/s e) l (𝓝 ((40/3)*r₀)) := by
    have hSmall := (effective_weight_scale hT).2.const_mul 4
    rw [mul_zero] at hSmall
    have h := (((hZ.sub hSmall).div hw one_ne_zero).div hRatio one_ne_zero)
    rw [sub_zero, div_one, div_one] at h
    refine h.congr' ?_
    filter_upwards [hE,hT,hS,heff,hProj] with e he ht hs hηe hq
    have hw : 0 < w e := by dsimp [w]; linarith [mul_nonneg he.le ht.1]
    have hS' : 0 < s e := fourthRoot_pos hηe
    have hEq : Z e = (a*w e) * hess 1 0 (η e) (q e) :=
      hess_effective_weights he ht hq.1.1
    change (((Z e/a-4)/fourthRoot e-4*(e*t e/fourthRoot e))/w e)/(s e/fourthRoot e) = _
    rw [hEq]
    have hwEq : w e = 1+e*t e := rfl
    field_simp [ha.ne', hs.ne', hS'.ne', hw.ne']
    rw [hwEq]
    ring
  obtain ⟨hGap,hDir⟩ := (near_minimizing_weak_hessian_edge hη
    (hProj.mono fun _ hq => hq.1)).mp hEdgeVal
  refine ⟨hRad, ?_, ?_⟩
  · have h := (hGap.mul hRatio).mul hV
    rw [mul_one,mul_one] at h
    refine h.congr' ?_
    filter_upwards [hProj,hP,hS,heff] with e hq hp hs heff
    have hv := hp.1.1.trans hp.1.2.1
    have he : 0 < s e := fourthRoot_pos heff
    change ((1 - (p e).1.1/(p e).1.2)/s e * (s e/fourthRoot e))*(p e).1.2 = _
    field_simp [he.ne',hs.ne',hv.ne']
  · have h := hDir.mul hRatio
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [heff,hS] with e heff hs
    have he : 0 < s e := fourthRoot_pos heff
    change ((p e).2.1+(p e).2.2)^2/s e * (s e/fourthRoot e) = _
    field_simp [he.ne',hs.ne']


private theorem geometry_gives_near_minimum {a : ℝ} (ha : 0 < a)
    (t cap : ℝ → ℝ) (p : ℝ → Sample)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e)
    (hCap : Tendsto cap (𝓝[>] 0) (𝓝 0))
    (hP : ∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections)
    (hB : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e / fourthRoot e ≤ B)
    (hRad : Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0))
    (hGap : Tendsto (fun e => ((p e).1.2-(p e).1.1)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀))
    (hDir : Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0)) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e => lineHessian (normalizeCost a (b e) (g e) (cap e)) (p e).1 (p e).2
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    Tendsto (fun e => (F e-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) := by
  intro b g F M
  let l := 𝓝[>] (0:ℝ)
  let v := fun e => (p e).1.2
  let η := fun e => e/(1+e*t e)
  let s := fun e => fourthRoot (η e)
  let w := fun e => 1+e*t e
  let q : ℝ → Sample := fun e => (((p e).1.1/v e,1), (p e).2)
  let G := fun e => hess a (b e) (g e) (p e)
  let Z := fun e => hess a (b e) (g e) (q e)
  let L := fun e => sInf (hess a (b e) (g e) '' cappedUnitDirections)
  have hE : ∀ᶠ e : ℝ in l, 0 < e := self_mem_nhdsWithin
  have hS : ∀ᶠ e : ℝ in l, 0 < fourthRoot e := hE.mono fun _ h => fourthRoot_pos h
  have hs : Tendsto fourthRoot l (𝓝 0) := fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  have hη : Tendsto η l (𝓝[>] 0) := (effective_weight_ratio hT).2
  have heff : ∀ᶠ e in l, 0 < η e := hη.eventually self_mem_nhdsWithin
  have hRatio : Tendsto (fun e => s e/fourthRoot e) l (𝓝 1) := (effective_weight_scale hT).1
  have hw : Tendsto w l (𝓝 1) := by
    simpa only [add_zero] using (effective_weight_ratio hT).1.const_add 1
  have hV : Tendsto v l (𝓝 1) := by
    have h := (hRad.mul hs).const_sub 1
    rw [zero_mul, sub_zero] at h
    exact h.congr' (hS.mono fun _ h => by rw [div_mul_cancel₀ _ h.ne', sub_sub_cancel])
  have hDepth : Tendsto (fun e => (p e).1.1) l (𝓝 1) := by
    have h := hV.sub (hGap.mul hs)
    rw [mul_zero,sub_zero] at h
    exact h.congr' (hS.mono fun _ h => by rw [div_mul_cancel₀ _ h.ne', sub_sub_cancel])
  have hQ : ∀ᶠ e in l, q e ∈ capEdgeUnitDirections := by
    filter_upwards [hP] with e hp
    have hv := hp.1.1.trans hp.1.2.1
    exact ⟨⟨⟨div_pos hp.1.1 hv, (div_lt_one hv).mpr hp.1.2.1, le_rfl⟩, hp.2⟩, rfl⟩
  have hR : Tendsto (fun e => (1-(q e).1.1)/s e) l (𝓝 r₀) := by
    have h := hGap.div (hV.mul hRatio) (by simp)
    rw [mul_one,div_one] at h
    refine h.congr' ?_
    filter_upwards [hP,hS,heff] with e hp hs he
    have hv := hp.1.1.trans hp.1.2.1
    have hv' : v e ≠ 0 := hv.ne'
    have hs' : s e ≠ 0 := (fourthRoot_pos he).ne'
    change ((v e-(p e).1.1)/fourthRoot e)/(v e*(s e/fourthRoot e)) =
      (1-(p e).1.1/v e)/s e
    field_simp [hs.ne',hv',hs']
  have hDir' : Tendsto (fun e => ((q e).2.1+(q e).2.2)^2/s e) l (𝓝 0) := by
    have h := hDir.div hRatio one_ne_zero
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hS,heff] with e hs he
    have hs' : s e ≠ 0 := (fourthRoot_pos he).ne'
    change (((p e).2.1+(p e).2.2)^2/fourthRoot e)/(s e/fourthRoot e) =
      ((p e).2.1+(p e).2.2)^2/s e
    field_simp [hs.ne',hs']
  have hEdge := (near_minimizing_weak_hessian_edge hη hQ).mpr ⟨hR,hDir'⟩
  change Tendsto (fun e => (hess 1 0 (η e) (q e)-4)/s e) l (𝓝 ((40/3)*r₀)) at hEdge
  have hZ : Tendsto (fun e => (Z e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) := by
    have hSmall := (effective_weight_scale hT).2.const_mul 4
    rw [mul_zero] at hSmall
    have h := (((hEdge.mul hw).mul hRatio).add hSmall)
    rw [mul_one,mul_one,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hE,hT,hS,heff,hQ] with e he ht hs hη hq
    have hEq : Z e = (a*w e) * hess 1 0 (η e) (q e) :=
      hess_effective_weights he ht hq.1
    change ((hess 1 0 (η e) (q e)-4)/s e * w e)*(s e/fourthRoot e) +
      4*(e*t e/fourthRoot e) = _
    rw [hEq]
    have hs' : s e ≠ 0 := (fourthRoot_pos hη).ne'
    field_simp [ha.ne',hs.ne',hs']
    dsimp [w]
    ring
  have hInv : Tendsto (fun e => ((v e^5)⁻¹-1)/fourthRoot e) l (𝓝 0) := by
    have hFactor := ((hV.pow 4).add ((hV.pow 3).add ((hV.pow 2).add (hV.add_const 1)))).div
      (hV.pow 5) (by simp)
    have h := hRad.mul hFactor
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hS,hP] with e hs hp
    have hv : 0 < v e := hp.1.1.trans hp.1.2.1
    change ((1-v e)/fourthRoot e)*((v e^4+(v e^3+(v e^2+(v e+1))))/v e^5) = _
    field_simp [hs.ne',hv.ne']
    ring
  have hZ4 : Tendsto (fun e => Z e/a) l (𝓝 4) := by
    have h := (hZ.mul hs).add_const 4
    rw [mul_zero,zero_add] at h
    exact h.congr' (hS.mono fun _ h => by rw [div_mul_cancel₀ _ h.ne', sub_add_cancel])
  have hG : Tendsto (fun e => (G e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) := by
    have h := (hInv.mul hZ4).add hZ
    rw [zero_mul,zero_add] at h
    refine h.congr' ?_
    filter_upwards [hP,hQ] with e hp hq
    have hv : 0 < v e := hp.1.1.trans hp.1.2.1
    have hScale : v e • (q e).1 = (p e).1 := by
      ext <;> simp [q, v, mul_div_cancel₀, hv.ne']
    have hEq := normalizeCost_zero_hessian_scale a (b e) (g e) hv hq.1.1 (p e).2
    rw [hScale, ← limitingHessian_eq hp.1, ← limitingHessian_eq hq.1.1] at hEq
    change G e = (v e^5)⁻¹ * Z e at hEq
    rw [hEq]
    ring
  have hG4 : Tendsto G l (𝓝 (4*a)) := by
    have h := ((hG.mul hs).add_const 4).mul_const a
    rw [mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [hS] with e he
    field_simp [ha.ne',he.ne']
    ring
  have hLV := (joint_curvature_limit ha t cap hT hC hCap).1
  change Tendsto (fun e => (L e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) at hLV
  have hNear : Tendsto (fun e => (G e-L e)/fourthRoot e) l (𝓝 0) := by
    have h := (hG.sub hLV).mul_const a
    rw [sub_self,zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hS] with e he
    field_simp [ha.ne',he.ne']
    ring
  exact (transfer_finite_cap_family ha t cap p hT hC hCap hP hB
    (Or.inr ⟨hG4,hDepth.eventually (Ici_mem_nhds (by norm_num))⟩)).mpr hNear

private theorem has_near_minimizing_family {a : ℝ} (ha : 0 < a) (t cap : ℝ → ℝ)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, cap e ∈ Ioc 0 1) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let F := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e)) p.1 p.2
    ∃ p : ℝ → Sample,
      (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections ∧
        0 ≤ F e (p e)-M e ∧ F e (p e)-M e < (fourthRoot e)^2) ∧
      Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) := by
  intro b g M F
  classical
  let l := 𝓝[>] (0:ℝ)
  let good := fun e => 0 < e ∧ t e ∈ Icc 0 1 ∧ cap e ∈ Ioc 0 1
  have hGood : ∀ᶠ e in l, good e := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hT,hC] with e hE hT hC
    exact ⟨hE,hT,hC⟩
  have hLower {e : ℝ} (he : good e) : BddBelow (F e '' cappedUnitDirections) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hb : 0 ≤ b e := mul_nonneg (mul_nonneg ha.le he.1.le) he.2.1.1
    have hg : 0 ≤ g e := mul_nonneg (mul_nonneg ha.le he.1.le) (sub_nonneg.mpr he.2.1.2)
    have hc := he.2.2
    have hPhys := (transformedCost_strictConvex_of_positive ha.le hb hg (Or.inl ha)).convexOn
    have hConv : ConvexOn ℝ (depthTriangle (cap e))
        (fun z => transformedCost a (b e) (g e) z - 0 / 2 * euclideanSquare z) := by
      simpa using hPhys.subset (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans hc.2⟩)
        (depthTriangle_convex (cap e))
    simpa using hessian_lower_of_normalized_convex ⟨hc.1.le,hc.2⟩
      ((normalize_modulus_iff (m := 0) hc).mp hConv) p hp
  have hExists (e : ℝ) (he : good e) :
      ∃ p ∈ cappedUnitDirections, F e p < M e + (fourthRoot e)^2 :=
    physicalModulus_has_approximate_hessian_minimum he.2.2
      (sq_pos_of_pos (fourthRoot_pos he.1)) (hLower he)
  let p := fun e => if he : good e then (hExists e he).choose else ((1/2,1),(1,0))
  have hP : ∀ᶠ e in l, p e ∈ cappedUnitDirections ∧
      0 ≤ F e (p e)-M e ∧ F e (p e)-M e < (fourthRoot e)^2 := by
    filter_upwards [hGood] with e he
    have hp : p e ∈ cappedUnitDirections ∧ F e (p e) < M e + (fourthRoot e)^2 := by
      simpa only [p,dite_eq_left he] using (hExists e he).choose_spec
    have hBest : M e ≤ F e (p e) := by
      dsimp only [M]
      rw [physicalModulus_eq_hessian_inf he.2.2 (hLower he)]
      exact csInf_le (hLower he) ⟨p e,hp.1,rfl⟩
    exact ⟨hp.1, sub_nonneg.mpr hBest, sub_lt_iff_lt_add'.mpr hp.2⟩
  have hS : Tendsto fourthRoot l (𝓝 0) := fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  refine ⟨p,hP,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS ?_ ?_
  · filter_upwards [hGood,hP] with e he hp
    exact div_nonneg hp.2.1 (fourthRoot_pos he.1).le
  · filter_upwards [hGood,hP] with e he hp
    apply (div_le_iff₀ (fourthRoot_pos he.1)).mpr
    nlinarith only [hp.2.2]

/-- Existence of near-minimizing samples and their bounded-ratio characterization. -/
theorem weighted_near_minimizer_localization :
    let readGap := fun p : Sample => p.1.2-p.1.1
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
    (∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1) →
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let error := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e))
      p.1 p.2 - M e
    let near := fun p : ℝ → Sample =>
      Tendsto (fun e => error e (p e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)
    ((∀ᶠ e : ℝ in 𝓝[>] 0, cap e ∈ Ioc 0 1) →
      ∃ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections ∧
        0 ≤ error e (p e) ∧ error e (p e) < (fourthRoot e)^2) ∧ near p) ∧
    ((∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e) →
      (∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e/fourthRoot e ≤ B) →
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (near p ↔
          Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun e => readGap (p e)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) ∧
          Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0))) := by
  intro readGap a ha t cap hT b g M error near
  refine ⟨has_near_minimizing_family ha t cap hT, ?_⟩
  intro hC hB p hP
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hS : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) :=
    fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  obtain ⟨B,hB'⟩ := hB
  have hCap : Tendsto cap (𝓝[>] 0) (𝓝 0) := by
    have hUpper := hS.const_mul B
    rw [mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (hC.mono fun _ h => h.le) ?_
    filter_upwards [hE,hB'] with e he h
    exact (div_le_iff₀ (fourthRoot_pos he)).mp h
  have hB : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e/fourthRoot e ≤ B := ⟨B,hB'⟩
  exact ⟨joint_near_minimizer_localization ha t cap p hT hC hCap hP hB,
    fun h => geometry_gives_near_minimum ha t cap p hT hC hCap hP hB h.1 h.2.1 h.2.2⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
