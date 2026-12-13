/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDepthSharpness
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDepthSharpness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A feasible sample family attaining the square-root depth scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum


/-! Weak-gap samples that witness the optimal finite-scale depth exponent. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open AllPathWeakGap FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit
open FiniteScaleWeakGapInfimum ProfileHalfGap MovingCapWeakGap
open FiniteScaleWeightedComparison

private theorem scalar_quadratic_excess {A b D z r : ℝ} (hA : 0 < A) (hD : 0 < D) (hz : 0 < z) (hr : 1 ≤ r)
    (hRoot : 2*z^4*(A*z+D*z)=3*b) :
    let F := centeredProfile A b D 0
    (F (r*z)-F z)/F z ≤ 3*(r-1)^2 := by
  intro F
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrz : 0 < r*z := mul_pos hr0 hz
  have hb : b = (2/3)*(A+D)*z^5 := by nlinarith only [hRoot]
  have hCoeff : 0 < A+D := add_pos hA hD
  have hVal : F z = (5/3)*(A+D)*z^2 := by
    unfold F centeredProfile
    rw [sub_zero, max_eq_right hz.le,neg_zero,max_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,hb]
    field_simp [hz.ne',hr0.ne',(ne_of_gt hCoeff)]
    ring
  have hFactor : (F (r*z)-F z)/F z =
      (r-1)^2*((3*r^3+6*r^2+4*r+2)/(5*r^3)) := by
    rw [hVal]
    unfold F centeredProfile
    rw [sub_zero, max_eq_right hrz.le,neg_zero,max_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,hb]
    field_simp [hz.ne',hr0.ne',(ne_of_gt hCoeff)]
    ring
  have hr2 : r ≤ r^2 := by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hr)]
  have hr3 : r^2 ≤ r^3 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]
  rw [hFactor]
  calc
    (r-1)^2*((3*r^3+6*r^2+4*r+2)/(5*r^3)) ≤ (r-1)^2*3 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (div_le_iff₀ (show 0 < 5*r^3 by positivity)).2
      nlinarith only [hr, hr2, hr3]
    _ = _ := mul_comm _ _

private theorem quadratic_actual_budget {H Q scale F P C₁ C₂ ε : ℝ}
    (hP : 0 < P) (hs : 0 < scale) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (he : 0 < ε) (heSmall : ε ≤ 1)
    (hQH : Q ≤ H)
    (hLower : (1-C₁*ε^3)*(scale*P) ≤ Q)
    (hUpper : H ≤ (1+C₂*ε^3)*(scale*F))
    (hScalar : (F-P)/P ≤ 3*ε^2) :
    0 < ε^3+(H-Q)/(scale*P) ∧
      ε^3+(H-Q)/(scale*P) ≤ (4+C₁+4*C₂)*ε^2 := by
  have hScale : 0 < scale*P := mul_pos hs hP
  have hE : 0 ≤ (H-Q)/(scale*P) := div_nonneg (sub_nonneg.mpr hQH) hScale.le
  refine ⟨add_pos_of_pos_of_nonneg (pow_pos he _) hE,?_⟩
  have hE2 : ε^2 ≤ 1 := by nlinarith only [he,heSmall,mul_nonneg he.le (sub_nonneg.mpr heSmall)]
  have hE3 : ε^3 ≤ ε^2 := by nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr heSmall)]
  have hF := (div_le_iff₀ hP).mp hScalar
  have hF' : F ≤ (1+3*ε^2)*P := by nlinarith only [hF]
  have hFT : F ≤ 4*P := hF'.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hE2]) hP.le)
  have hUpper' : H ≤ scale*F+(4*C₂*ε^3)*(scale*P) := by
    nlinarith only [hUpper,mul_le_mul_of_nonneg_left hFT
      (show 0 ≤ C₂*ε^3*scale by positivity)]
  have hCompare := mul_le_mul_of_nonneg_left hF hs.le
  have hDiv : (H-Q)/(scale*P) ≤ (3+C₁+4*C₂)*ε^2 := by
    apply (div_le_iff₀ hScale).2
    have hCtl := mul_le_mul_of_nonneg_left hE3
      (show 0 ≤ (C₁+4*C₂)*(scale*P) by positivity)
    nlinarith only [hUpper',hLower,hCompare,hCtl]
  linarith only [hE3,hDiv]


private theorem perturbed_sample_upper {rho z : ℝ} (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    ∃ C ≥ 0, ∃ eta > 0, ∀ ε ∈ Ioo 0 eta,
      let t := ε^3
      let g := t*z*(1+ε)
      let d := (Real.sqrt 2/2,-(Real.sqrt 2/2))
      let p := ((1-g-g,1),d)
      p ∈ cappedUnitDirections ∧
      lineHessian (normalizeCost 1 0 (t^5) rho) p.1 p.2 - diagonalCurvature rho 1 ≤
        (1+C*t)*(t^2*F (z*(1+ε))) := by
  intro A D b F
  obtain ⟨C,hC,_,_,eta,hEta,hLocal⟩ := weighted_pointwise hRho hRoot
  let B := 4*z+1
  have hB : 0 < B := by dsimp [B]; positivity
  let small := min 1 (min (1/B) (eta/B))
  refine ⟨4*C*z,by positivity,small,lt_min zero_lt_one (lt_min (by positivity) (by positivity)),?_⟩
  intro ε hε t g d p
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have ht : 0 < t := pow_pos hε.1 _
  have hg : 0 < g := by dsimp [g]; have := hε.1; positivity
  have htε : t ≤ ε := by
    dsimp [t]
    have h2 : ε^2 ≤ 1 := by
      calc
        ε^2 ≤ 1^2 := pow_le_pow_left₀ hε.1.le hε1 _
        _ = 1 := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_right h2 hε.1.le]
  have hgBound : g ≤ 2*z*t := by
    have h := mul_le_mul_of_nonneg_left hε1 (show 0 ≤ t*z by positivity)
    dsimp [g]
    nlinarith only [h]
  have hWindow : 2*g < eta := by
    have h := (lt_div_iff₀ hB).mp (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp [B] at h
    nlinarith only [h, hgBound, mul_le_mul_of_nonneg_left htε hz.le, hε.1]
  have hUnit : euclideanSquare d = 1 := anti_diagonal_unit
  have hgHalf : 2*g < 1 := by
    have h := (lt_div_iff₀ hB).mp (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [B] at h
    nlinarith only [h, hgBound, mul_le_mul_of_nonneg_left htε hz.le, hε.1]
  have hmG : (1-g)+g ≤ 1 := by linarith
  have hm : g < 1-g := by linarith only [hgHalf]
  have hNear : |rho-rho|+1-(1-g-g) < eta := by
    rw [sub_self,abs_zero,zero_add]
    linarith only [hWindow]
  have hTrial := (hLocal hRho hg hm hmG (show 0 ≤ t^5 by positivity)
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hNear).2
  simp only [mul_zero,sub_zero,mul_one,sub_self,abs_zero,zero_add,div_self hRho.1.ne',min_self] at hTrial
  have hEq : A*g^2+D*((1-g-1)^2-(1-1)^2)+t^5*b/g^3 = t^2*F (z*(1+ε)) := by
    dsimp [F,centeredProfile]
    have hPos : 0 < z*(1+ε) := by have := hε.1; positivity
    rw [sub_zero,max_eq_right hPos.le,neg_zero,max_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    dsimp [g]
    field_simp [ht.ne',hz.ne',ne_of_gt (show 0 < 1+ε by have := hε.1; positivity)]
    ring
  have hTrial' :
      lineHessian (normalizeCost 1 0 (t^5) rho) p.1 p.2 - diagonalCurvature rho 1 ≤
        (1+C*(2*g))*(t^2*F (z*(1+ε))) := by
    have hEq' : A*g^2+D*(1-g-1)^2+t^5*b/g^3 = t^2*F (z*(1+ε)) := by
      simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using hEq
    rw [← hEq']
    have hCoeff : 1-(1-g-g) = 2*g := by ring
    rw [hCoeff] at hTrial
    simpa only [p,d,A,D,b,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,show 1-g+g = 1 by ring] using hTrial
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hRho.2)
  have hD : 0 < D := by
    dsimp [D]
    apply div_pos (mul_pos hRho.1 _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hRho.2) 2))
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hRho.2)
  have hF : 0 ≤ F (z*(1+ε)) := by
    dsimp [F,centeredProfile]
    simp only [sub_zero, neg_zero,max_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    have hε' := hε.1
    positivity
  refine ⟨⟨⟨by dsimp [p]; linarith only [hgHalf],
    by dsimp [p]; linarith only [hg], le_rfl⟩,hUnit⟩,?_⟩
  apply hTrial'.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hF)
  nlinarith only [mul_le_mul_of_nonneg_left hgBound hC]

private theorem exact_depth_errors {t z ε : ℝ} (ht : 0 < t) (hz : 0 < z) (he : 0 ≤ ε) :
    let g := t*z*(1+ε)
    let m := 1-g
    |g/(t*z)-1| = ε ∧ |m-(1-t*z)|/(t*z) = ε := by
  intro g m
  have htz := mul_pos ht hz
  have hRatio : g/(t*z) = 1+ε := by dsimp [g]; field_simp
  have hMean : m-(1-t*z) = -(t*z)*ε := by dsimp [m,g]; ring
  rw [hRatio,add_sub_cancel_left,abs_of_nonneg he,hMean,neg_mul,abs_neg,abs_mul,
    abs_of_pos htz,abs_of_nonneg he]
  exact ⟨rfl,mul_div_cancel_left₀ _ htz.ne'⟩

/-- Both normalized depth errors equal the perturbation while the actual excess is quadratic. -/
theorem finite_scale_depth_exponent_witness :
    let readH (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      let (c,t,s,p) := input
      lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P := sInf (centeredProfile A b D 0 '' Ioi 0)
    ∃ z > 0, centeredProfile A b D 0 z = P ∧ ∃ C ≥ 0, ∃ eta > 0,
      ∀ ε ∈ Ioo 0 eta,
      let t := ε^3
      let g := t*z*(1+ε)
      let d := (Real.sqrt 2/2,-(Real.sqrt 2/2))
      let p := ((1-g-g,1),d)
      let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho,t,0,p)
      let Q := sInf (H '' cappedUnitDirections)
      let delta := t+(H p-Q)/(t^2*P)
      let halfGap := (p.1.2-p.1.1)/2
      let meanDepth := (p.1.1+p.1.2)/2
      p ∈ cappedUnitDirections ∧ 0 < delta ∧ delta ≤ C*ε^2 ∧
        |halfGap/(t*z)-1| = ε ∧ |meanDepth-(1-t*z)|/(t*z) = ε := by
  intro readH rho hRoot A D b P
  obtain ⟨_,hInterval,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hRho.2)
  have hD : 0 < D := by
    dsimp [D]
    apply div_pos (mul_pos hRho.1 _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hRho.2) 2))
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hRho.2)
  obtain ⟨y,hy,_,_⟩ := centered_profile_optimizer hA hb hD
  let z := y 0
  have hz : 0 < z := (hy 0).1.1
  have hMin : centeredProfile A b D 0 z = P := (hy 0).2.2.1
  have hStat : 2*z^4*(A*z+D*z) = 3*b := by
    have h := (hy 0).2.1
    change 2*z^4*(A*z+D*max 0 (z-0)) = 3*b at h
    rwa [sub_zero,max_eq_right hz.le] at h
  have hP : 0 < P := by
    rw [← hMin,centeredProfile,sub_zero,max_eq_right hz.le,neg_zero,max_self]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    positivity
  obtain ⟨C₁,hC₁,eta₁,hEta₁,hInf⟩ := finite_scale_weak_gap_infimum hRoot
  obtain ⟨C₂,hC₂,eta₂,hEta₂,hTrial⟩ := perturbed_sample_upper hRho hRoot hz
  let eta := min 1 (min eta₁ eta₂)
  refine ⟨z,hz,hMin,4+C₁+4*C₂,by positivity,eta,lt_min zero_lt_one (lt_min hEta₁ hEta₂),?_⟩
  intro ε hε t g d p H Q delta halfGap meanDepth
  have hεOne : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have ht : 0 < t := pow_pos hε.1 _
  have htε : t ≤ ε := by
    have h2 : ε^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hε.1.le hεOne 2
    dsimp [t]
    nlinarith only [mul_le_mul_of_nonneg_right h2 hε.1.le]
  have hNear : |rho-rho|+t < eta₁ := by
    simpa only [sub_self,abs_zero,zero_add] using
      htε.trans_lt (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hSplit : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hLower := (hInf hRho ht hSplit hNear).2
  simp only [sub_self,abs_zero,zero_add,div_self hRho.1.ne',zero_div,min_self,
    mul_zero,sub_zero,mul_one] at hLower
  have hH (q : (ℝ × ℝ) × (ℝ × ℝ)) : H q =
      lineHessian (normalizeCost 1 0 (t^5) rho) q.1 q.2 := by
    dsimp [H,readH]
    rw [mul_zero,sub_zero,mul_one]
  change |(sInf ((fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (normalizeCost 1 0 (t^5) rho) q.1 q.2) '' cappedUnitDirections) -
    diagonalCurvature rho 1)/(t^2*P)-1| ≤ C₁*t at hLower
  have hHfun : H = (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 0 (t^5) rho) q.1 q.2) := funext hH
  rw [← hHfun] at hLower
  change |(Q-diagonalCurvature rho 1)/(t^2*P)-1| ≤ C₁*t at hLower
  have hDen : 0 < t^2*P := by positivity
  have hLower' : (1-C₁*t)*(t^2*P) ≤ Q-diagonalCurvature rho 1 := by
    apply (le_div_iff₀ hDen).mp
    linarith only [(abs_le.mp hLower).1]
  obtain ⟨hp,hUpper⟩ := hTrial ε ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hBdd : BddBelow (H '' cappedUnitDirections) := by
    refine ⟨capBaseline rho rho,?_⟩
    rintro _ ⟨p',hp',rfl⟩
    have hc : rho ∈ Ioc 0 1 := ⟨hRho.1,hRho.2.le⟩
    have hAnchor := (pure_anchor_glb_image hRho hRoot).1 ⟨p',hp',rfl⟩
    have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc hp'
    rw [hH]
    rw [hessian_add_weights hc hp',zero_mul,add_zero]
    exact hAnchor.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) hOuter))
  have hQH := csInf_le hBdd (show H p ∈ H '' cappedUnitDirections from ⟨p,hp,rfl⟩)
  have hFE := scalar_quadratic_excess hA hD hz (r := 1+ε) (by linarith only [hε.1]) hStat
  change (centeredProfile A b D 0 ((1+ε)*z)-centeredProfile A b D 0 z) /
    centeredProfile A b D 0 z ≤ 3*(1+ε-1)^2 at hFE
  rw [hMin,mul_comm (1+ε) z,show 1+ε-1 = ε by ring] at hFE
  rw [← hH p] at hUpper
  have hResult := quadratic_actual_budget hP (pow_pos ht 2) hC₁ hC₂ hε.1 hεOne
    (sub_le_sub_right hQH (diagonalCurvature rho 1)) hLower' hUpper hFE
  have hResult' : 0 < delta ∧ delta ≤ (4+C₁+4*C₂)*ε^2 := by
    simpa only [sub_sub_sub_cancel_right] using hResult
  have hHalfGap : halfGap = g := by dsimp [halfGap,p]; ring
  have hMeanDepth : meanDepth = 1-g := by dsimp [meanDepth,p]; ring
  rw [hHalfGap,hMeanDepth]
  exact ⟨hp,hResult'.1,hResult'.2,exact_depth_errors ht hz hε.1.le⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness
