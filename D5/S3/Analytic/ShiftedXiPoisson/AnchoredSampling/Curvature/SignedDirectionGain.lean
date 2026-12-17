/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Directional gain at fixed weak-gap recovery depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization

/-! The optimizing direction of the actual Hessian at fixed weak-gap recovery depths. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit

private theorem exact_directional_minimum {A B Q : ℝ} (hDiag : Q < A) :
    let D := A - Q
    let E := 2 * B^2 / (Real.sqrt (D^2 + 4 * B^2) + D)
    let s := Real.sqrt (B^2 + (D+E)^2)
    let a := -B/s
    let b := (D+E)/s
    0 ≤ E ∧ 0 < b ∧ a^2+b^2 = 1 ∧
      A*a^2+2*B*a*b+Q*b^2 = Q-E ∧
      ∀ u v : ℝ, u^2+v^2=1 → Q-E ≤ A*u^2+2*B*u*v+Q*v^2 := by
  intro D E s a b
  have hD : 0 < D := sub_pos.mpr hDiag
  let r := Real.sqrt (D^2+4*B^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = D^2+4*B^2 := Real.sq_sqrt (by positivity)
  have hSum : 0 < r+D := add_pos_of_nonneg_of_pos hr0 hD
  have hE0 : 0 ≤ E := div_nonneg (by positivity) hSum.le
  have hEform : E = (r-D)/2 := by
    apply (div_eq_iff hSum.ne').mpr
    nlinarith only [hr]
  have hRoot : E*(D+E) = B^2 := by rw [hEform]; nlinarith only [hr]
  let T := D+E
  have hT : 0 < T := add_pos_of_pos_of_nonneg hD hE0
  have hs2 : s^2 = B^2+T^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity : 0 < B^2+T^2)
  have ha : a*s = -B := div_mul_cancel₀ _ hs.ne'
  have hb : b*s = T := div_mul_cancel₀ _ hs.ne'
  have hUnit : a^2+b^2 = 1 := by
    dsimp [a,b]
    rw [div_pow,div_pow,← add_div,neg_sq,hs2,div_self (by positivity)]
  have hSquare (u v : ℝ) (hUV : u^2+v^2=1) :
      (A*u^2+2*B*u*v+Q*v^2-(Q-E))*T = (T*u+B*v)^2 := by
    change E*T = B^2 at hRoot
    have hT' : T = A-Q+E := rfl
    calc
      _ = T*(T*u^2+2*B*u*v+E*v^2) := by
        rw [hT']
        linear_combination (Q-E)*(A-Q+E)*hUV
      _ = _ := by linear_combination v^2*hRoot
  have hab : T*a+B*b = 0 := by
    apply mul_right_cancel₀ hs.ne'
    calc
      (T*a+B*b)*s = T*(a*s)+B*(b*s) := by ring
      _ = 0 := by rw [ha,hb]; ring
      _ = 0*s := by ring
  refine ⟨hE0,div_pos hT hs,hUnit,?_,?_⟩
  · have h := hSquare a b hUnit
    rw [hab,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hT.ne')
  · intro u v hUV
    have h := hSquare u v hUV
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.symm ▸ sq_nonneg (T*u+B*v)) hT)

private theorem radial_numerator_slope {rho g : ℝ} (hrho : anchorRadialNumerator rho = 0)
    (hg : g ≠ 0) :
    -anchorRadialNumerator (rho*(1-g))/g =
      rho*(-76+106*rho-72*rho^2) - (53-72*rho)*rho^2*g - 24*rho^3*g^2 := by
  apply (div_eq_iff hg).2
  unfold anchorRadialNumerator at hrho ⊢
  linear_combination -hrho

open FiniteScaleGapComparison
open private normalized_anchor_hessian_formula hessianQuadraticNumerator from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open private mixedCoefficient mixed_decomposition from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (D)

noncomputable def coordinateMixed (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℝ :=
  (lineHessian f x (0,1)-lineHessian f x (1,0))/2

private theorem anchor_mixed {c m g : ℝ} (hm : 0 < m) (hg : |g| < m)
    (hc : c * m < 1) :
    coordinateMixed (normalizeCost 1 0 0 c) (m-g,m+g) = g*mixedCoefficient c m g := by
  have hRatio : (g/m)^2 < 1 := by
    have hl : |g/m| < 1 := by rwa [abs_div, abs_of_pos hm, div_lt_one hm]
    simpa only [sq_abs, one_pow] using (sq_lt_sq₀ (abs_nonneg (g/m)) zero_le_one).2 hl
  have h1 := normalized_anchor_hessian_formula c m g (1/2) (1/2) hm hg hc
  have h2 := normalized_anchor_hessian_formula c m g (1/2) (-(1/2)) hm hg hc
  norm_num only [sub_self, add_halves, sub_neg_eq_add, add_neg_cancel] at h1 h2
  unfold coordinateMixed
  rw [h1,h2,← mixed_decomposition hm hc hRatio]
  unfold hessianQuadraticNumerator
  change (_ / D c m g - _ / D c m g)/2 = _ / (2*D c m g)
  have hd : D c m g ≠ 0 := by unfold D; positivity
  field_simp [hd]
  ring

private theorem outer_mixed_scaled_tendsto_zero {rho z : ℝ} (hRho : rho ∈ Ioo 0 1)
    (hz : 0 < z) :
    Tendsto (fun t : ℝ => t^3*coordinateMixed (normalizeCost 0 0 1 rho) (1-2*(t*z),1))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,eta,hEta,h⟩ := finite_scale_gap_comparison hRho
  let e := min (1/(2*z)) (eta/(2*z))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have htLimit : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hTarget : Tendsto (fun t : ℝ => (2*C/z^2)*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htLimit
  apply squeeze_zero_norm' _ hTarget
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] 0, t < e := htLimit.eventually (Iio_mem_nhds he)
  filter_upwards [hPos,hNear] with t ht hte
  let g := t*z
  let u := 1-2*g
  have hg : 0 < g := mul_pos ht hz
  have hu : 0 < u := by
    have h1 := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp
      (hte.trans_le (min_le_left _ _))
    dsimp [u,g]
    linarith only [h1]
  have huv : u < 1 := by dsimp [u]; linarith only [hg]
  have hWindow : |rho-rho|+1-u < eta := by
    have h1 := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp
      (hte.trans_le (min_le_right _ _))
    simp only [sub_self,abs_zero,zero_add]
    dsimp [u,g]
    linarith only [h1]
  have hGap : halfGap (u,1) = g := by unfold halfGap u; ring
  let f := lineHessian (normalizeCost 0 0 1 rho) (u,1)
  have hDir (d : ℝ × ℝ) (hd : euclideanSquare d = 1) (hSum : d.1+d.2 = 1) :
      |g^3*f d-leadingGap rho 1/2| ≤ C*(2*g) := by
    have h0 := h hRho hu huv le_rfl (show (0:ℝ) ∈ Icc 0 1 by norm_num) hWindow d hd
    change |(halfGap (u,1))^3*(0*lineHessian (normalizeCost 0 1 0 rho) (u,1) d +
      (1-0)*f d) - leadingGap rho 1*(1-(d.1+d.2)^2/2)| ≤ C*(|rho-rho|+1-u) at h0
    have hDepth : 1-u = 2*g := by unfold u; ring
    rw [hGap,hSum] at h0
    norm_num only [zero_mul, sub_zero, one_mul, zero_add, one_pow, sub_self, abs_zero] at h0
    rw [hDepth] at h0
    convert h0 using 2; ring
  have h0 := hDir (0,1) (by norm_num [euclideanSquare]) (by norm_num)
  have h1 := hDir (1,0) (by norm_num [euclideanSquare]) (by norm_num)
  have hTri := (abs_sub (g^3*f (0,1)-leadingGap rho 1/2)
    (g^3*f (1,0)-leadingGap rho 1/2)).trans (add_le_add h0 h1)
  change ‖t^3*((f (0,1)-f (1,0))/2)‖ ≤ (2*C/z^2)*t
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht _)]
  have hEq : g^3*f (0,1)-leadingGap rho 1/2-(g^3*f (1,0)-leadingGap rho 1/2) =
      g^3*(f (0,1)-f (1,0)) := by ring
  rw [hEq,abs_mul,abs_of_pos (pow_pos hg _)] at hTri
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hBound := (le_div_iff₀ (pow_pos hg 3)).2 (by nlinarith only [hTri] :
    |f (0,1)-f (1,0)| * g^3 ≤ 4*C*g)
  calc
    _ ≤ t^3*((4*C*g/g^3)/2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hBound (by norm_num)) (pow_nonneg ht.le _)
    _ = _ := by
      dsimp [g]
      field_simp [ht.ne',hz.ne']
      ring

private theorem anchor_mixed_quadratic_limit {rho z : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z) :
    Tendsto (fun t : ℝ => coordinateMixed (normalizeCost 1 0 0 rho) (1-2*(t*z),1)/t^2)
      (𝓝[>] 0) (𝓝 (rho*(-76+106*rho-72*rho^2)*z^2/(2*(1-rho)^2))) := by
  let slope := rho*(-76+106*rho-72*rho^2)
  let q (g : ℝ) := slope - (53-72*rho)*rho^2*g - 24*rho^3*g^2
  let m (t : ℝ) := 1-t*z
  let x (t : ℝ) := rho*m t
  let j (t : ℝ) := t*z/m t
  let coef (t : ℝ) := 24*(x t)^3-42*(x t)^2+20*x t-8
  let denom (t : ℝ) := 2*(m t)^6*(1-x t)^2*(1-(j t)^2)^4
  let F (t : ℝ) := z^2*(q (t*z)+coef t*(t*z)/(m t)^2-(x t)^2*(t*z)^3/(m t)^4)/denom t
  have hm0 : m 0 ≠ 0 := by simp [m]
  have hDen0 : denom 0 ≠ 0 := by
    simp [denom,m,x,j,(sub_pos.mpr hr.2).ne']
  have hF : ContinuousAt F 0 := by
    dsimp [F]
    fun_prop (disch := first | exact hm0 | exact pow_ne_zero _ hm0 | exact hDen0)
  have hValue : F 0 = rho*(-76+106*rho-72*rho^2)*z^2/(2*(1-rho)^2) := by
    simp [F,q,slope,m,x,j,denom]
    ring
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rw [← hValue]
  refine (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/(2*z) :=
    hT.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hPos,hSmall] with t ht hSmall
  let g := t*z
  have hg : 0 < g := mul_pos ht hz
  have h2 := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp hSmall
  have hgm : g < m t := by dsimp [g,m]; linarith only [h2]
  have hma : 0 < m t := hg.trans hgm
  have hx : rho*m t < 1 := by
    apply (mul_le_of_le_one_right hr.1.le _).trans_lt hr.2
    dsimp [m]
    linarith only [hg]
  have hAt := anchor_mixed (c := rho) hma (by rwa [abs_of_pos hg]) hx
  have hp : (m t-g,m t+g) = (1-2*(t*z),1) := by
    apply Prod.ext <;> dsimp [m,g] <;> ring
  rw [hp] at hAt
  rw [hAt]
  have hSlope : -anchorRadialNumerator (x t) = g*q g := by
    have hh := (div_eq_iff hg.ne').mp (radial_numerator_slope hRoot hg.ne')
    change -anchorRadialNumerator (rho*(1-g)) = _ at hh
    change -anchorRadialNumerator (rho*(1-g)) = _
    rw [hh]
    unfold q slope
    ring
  change F t = g*mixedCoefficient rho (m t) g/t^2
  unfold mixedCoefficient
  change F t = g*((-anchorRadialNumerator (x t) + coef t * (j t)^2 -
    (x t)^2*(j t)^4)/denom t)/t^2
  rw [hSlope]
  have hJ : (j t)^2 < 1 := by
    have hh := (div_lt_one hma).2 hgm
    have hp := div_nonneg hg.le hma.le
    simpa only [one_pow] using (sq_lt_sq₀ hp zero_le_one).2 hh
  have hDen : denom t ≠ 0 := by
    unfold denom
    apply ne_of_gt
    have hX : 0 < 1-x t := sub_pos.mpr hx
    have hY : 0 < 1-(j t)^2 := sub_pos.mpr hJ
    positivity
  unfold F j
  dsimp [g]
  field_simp [hma.ne',hDen,ht.ne']

private theorem recovery_depths_eventually {z : ℝ} (hz : 0 < z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (1-2*(t*z),(1:ℝ)) ∈ depthTriangle 1 := by
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/(2*z) :=
    hT.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hPos,hSmall] with t ht htSmall
  have h2 := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp htSmall
  have hg := mul_pos ht hz
  exact ⟨by linarith only [h2],by linarith only [hg],le_rfl⟩

private theorem actual_mixed_quadratic_limit {rho z : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z) :
    Tendsto (fun t : ℝ => coordinateMixed (normalizeCost 1 0 (t^5) rho) (1-2*(t*z),1)/t^2)
      (𝓝[>] 0) (𝓝 (rho*(-76+106*rho-72*rho^2)*z^2/(2*(1-rho)^2))) := by
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hCap : rho ∈ Ioc 0 1 := ⟨hr.1,hr.2.le⟩
  have h := (anchor_mixed_quadratic_limit hr hRoot hz).add
    (outer_mixed_scaled_tendsto_zero hr hz)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hPos,recovery_depths_eventually hz] with t ht hx
  let x : ℝ × ℝ := (1-2*(t*z),1)
  have hp0 : (x,((0,1):ℝ × ℝ)) ∈ cappedUnitDirections :=
    ⟨hx,by norm_num [euclideanSquare]⟩
  have hp1 : (x,((1,0):ℝ × ℝ)) ∈ cappedUnitDirections :=
    ⟨hx,by norm_num [euclideanSquare]⟩
  change coordinateMixed (normalizeCost 1 0 0 rho) x/t^2 +
    t^3*coordinateMixed (normalizeCost 0 0 1 rho) x =
      coordinateMixed (normalizeCost 1 0 (t^5) rho) x/t^2
  unfold coordinateMixed
  have h0 := hessian_add_weights (α := 1) (β := 0) (γ := t^5) hCap hp0
  have h1 := hessian_add_weights (α := 1) (β := 0) (γ := t^5) hCap hp1
  change lineHessian (normalizeCost 1 0 (t^5) rho) x (0,1) = _ at h0
  change lineHessian (normalizeCost 1 0 (t^5) rho) x (1,0) = _ at h1
  rw [h0,h1]
  simp only [zero_mul,add_zero]
  field_simp [ht.ne']
  ring

private theorem actual_diagonal_limit {rho z : ℝ} (hr : rho ∈ Ioo 0 1) (hz : 0 < z)
    {d : ℝ × ℝ} (hd : euclideanSquare d = 1) :
    Tendsto (fun t : ℝ => lineHessian (normalizeCost 1 0 (t^5) rho) (1-2*(t*z),1) d)
      (𝓝[>] 0) (𝓝 (lineHessian (normalizeCost 1 0 0 rho) (1,1) d)) := by
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hCap : rho ∈ Ioc 0 1 := ⟨hr.1,hr.2.le⟩
  let x (t : ℝ) : ℝ × ℝ := (1-2*(t*z),1)
  let A (t : ℝ) := lineHessian (normalizeCost 1 0 0 rho) (x t) d
  let J (t : ℝ) := t^5*lineHessian (normalizeCost 0 0 1 rho) (x t) d
  have hDom : (rho,((1:ℝ),(1:ℝ))) ∈ PureAnchorCurvatureLimit.anchorDomain :=
    ⟨zero_lt_one,zero_lt_one,by linarith only [hr.2]⟩
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (lineHessian (normalizeCost 1 0 0 rho) (1,1) d)) := by
    have hMap : Continuous (fun t : ℝ => (rho,x t,d)) := by dsimp [x]; fun_prop
    have hAt : (rho,x 0,d) = (rho,((1:ℝ),(1:ℝ)),d) := by simp [x]
    have hA := PureAnchorCurvatureLimit.anchorHessian_continuousAt (α := 1) (d := d) hDom
    have hCont : ContinuousAt A 0 := by
      change ContinuousAt ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        lineHessian (normalizeCost 1 0 0 p.1) p.2.1 p.2.2) ∘
          (fun t : ℝ => (rho,x t,d))) 0
      exact ContinuousAt.comp (x := 0) (hAt.symm ▸ hA) hMap.continuousAt
    simpa [A,x] using hCont.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨C,hC,eta,hEta,hGap⟩ := finite_scale_gap_comparison hr
  let L := leadingGap rho 1*(1-(d.1+d.2)^2/2)
  have hJ : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    let M := (|L|+2*C*z)/z^3
    have hPow : Tendsto (fun t : ℝ => M*t^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hT.pow 2)
    apply squeeze_zero_norm' _ hPow
    have hNear : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min 1 (eta/(2*z)) :=
      hT.eventually (Iio_mem_nhds (lt_min zero_lt_one (by positivity)))
    filter_upwards [hPos,recovery_depths_eventually hz,hNear] with t ht hx htNear
    have hx' : x t ∈ depthTriangle 1 := hx
    let g := t*z
    have hg : 0 < g := mul_pos ht hz
    have ht1 : t ≤ 1 := htNear.le.trans (min_le_left _ _)
    have hEnv : |rho-rho|+1-(x t).1 < eta := by
      rw [sub_self,abs_zero,zero_add]
      have h := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp
        (htNear.trans_le (min_le_right _ _))
      dsimp [x]
      linarith only [h]
    have hLoc := hGap hr hx'.1 hx'.2.1 hx'.2.2
      (show (0:ℝ) ∈ Icc 0 1 by norm_num) hEnv d hd
    let H := lineHessian (normalizeCost 0 0 1 rho) (x t) d
    have hG : halfGap (x t) = g := by unfold halfGap x g; dsimp; ring
    have hEnv' : |rho-rho|+1-(x t).1 = 2*g := by simp [x,g]
    change |(halfGap (x t))^3*(0*lineHessian (normalizeCost 0 1 0 rho) (x t) d+
      (1-0)*H)-L| ≤ C*(|rho-rho|+1-(x t).1) at hLoc
    simp only [hG,hEnv',zero_mul,zero_add,sub_zero,one_mul] at hLoc
    have hAbs : |g^3*H| ≤ |L|+2*C*g := by
      have h := (abs_add_le (g^3*H-L) L).trans (add_le_add_left hLoc |L|)
      rw [sub_add_cancel] at h
      linarith only [h]
    rw [abs_mul,abs_of_pos (pow_pos hg _)] at hAbs
    have hgCtl : g ≤ z := by dsimp [g]; simpa using mul_le_mul_of_nonneg_right ht1 hz.le
    have hAbs' := hAbs.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hgCtl (show 0 ≤ 2*C by positivity)] :
        |L|+2*C*g ≤ |L|+2*C*z)
    have hOuter : |H| ≤ (|L|+2*C*z)/g^3 := (le_div_iff₀ (pow_pos hg _)).2
      (by linarith only [hAbs'])
    change ‖t^5*H‖ ≤ M*t^2
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht _)]
    calc
      _ ≤ t^5*((|L|+2*C*z)/g^3) := mul_le_mul_of_nonneg_left hOuter (pow_nonneg ht.le _)
      _ = _ := by
        dsimp [M,g]
        field_simp [ht.ne',hz.ne']
  have h := hA.add hJ
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [recovery_depths_eventually hz] with t hx
  have hp : (x t,d) ∈ cappedUnitDirections := ⟨hx,hd⟩
  change lineHessian (normalizeCost 1 0 0 rho) (x t) d+
      t^5*lineHessian (normalizeCost 0 0 1 rho) (x t) d =
    lineHessian (normalizeCost 1 0 (t^5) rho) (x t) d
  have h' := hessian_add_weights (α := 1) (β := 0) (γ := t^5) hCap hp
  simpa only [zero_mul,add_zero] using h'.symm

open private rationalDomain isOpen_rationalDomain normalizeCost_slice_smoothOn from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open private diagonals_at_zero_gap from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (meanDiagonal gapDiagonal)

noncomputable def meanDirection : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
noncomputable def gapDirection : ℝ × ℝ := (-(Real.sqrt 2/2),Real.sqrt 2/2)

theorem half_sqrt_two_sq : (Real.sqrt 2/2)^2 = (1:ℝ)/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem mean_direction_unit : euclideanSquare meanDirection = 1 := by
  simp [euclideanSquare,meanDirection,half_sqrt_two_sq]
  norm_num

theorem gap_direction_unit : euclideanSquare gapDirection = 1 := by
  simp [euclideanSquare,gapDirection,half_sqrt_two_sq]
  norm_num

theorem recovery_basis_quadratic {c w : ℝ} (hc : c ∈ Icc 0 1)
    {x : ℝ × ℝ} (hx : x ∈ depthTriangle 1) (a b : ℝ) :
    let f := normalizeCost 1 0 w c
    let H := lineHessian f x
    H (a • meanDirection+b • gapDirection) =
      H meanDirection*a^2+2*coordinateMixed f x*a*b+H gapDirection*b^2 := by
  intro f H
  let u := meanDirection
  let v := gapDirection
  let L := iteratedFDeriv ℝ 2 f x
  let B (d : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ (L.curryLeft d)
  have hB : ∀ d, H d = B d d := by
    intro d
    have hOpen : IsOpen ((fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain) :=
      isOpen_rationalDomain.preimage (by fun_prop)
    have hEq : (Fin.cons d (Fin.snoc 0 d) : Fin 2 → ℝ × ℝ) = fun _ => d := by
      funext i
      fin_cases i <;> rfl
    rw [show H d = L (fun _ => d) from
      line_second_eq_second_frechet hOpen (normalizeCost_slice_smoothOn 1 0 w c)
        (mem_rationalDomain hc hx) d]
    simp only [B, continuousMultilinearCurryFin1_apply,
      ContinuousMultilinearMap.curryLeft_apply, hEq]
  have hExpand (p q : ℝ) : H (p • u+q • v) =
      p^2*H u+q^2*H v+p*q*(B u v+B v u) := by
    simp only [hB,B,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  let s := Real.sqrt 2/2
  have hs : s^2 = 1/2 := half_sqrt_two_sq
  have hV : s • u+s • v = ((0,1):ℝ × ℝ) := by
    apply Prod.ext
    · change s*s+s*(-s) = 0
      ring
    · change s*s+s*s = 1
      nlinarith only [hs]
  have hU : s • u+(-s) • v = ((1,0):ℝ × ℝ) := by
    apply Prod.ext
    · change s*s+(-s)*(-s) = 1
      nlinarith only [hs]
    · change s*s+(-s)*s = 0
      ring
  have h0 := hExpand s s
  have h1 := hExpand s (-s)
  rw [hV] at h0
  rw [hU,neg_sq] at h1
  have hMixed : 2*coordinateMixed f x = B u v+B v u := by
    change 2*((H (0,1)-H (1,0))/2) = _
    have hCross := congrArg (fun y => y*(B u v+B v u)) hs
    nlinarith only [h0,h1,hCross]
  change H (a • u+b • v) = H u*a^2+2*coordinateMixed f x*a*b+H v*b^2
  rw [hMixed,hExpand]
  ring

private theorem positive_collision_separation {rho : ℝ} (hRho : rho < 1) :
    0 < lineHessian (normalizeCost 1 0 0 rho) (1,1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1,1) gapDirection := by
  have hCap : rho*1 < 1 := by simpa using hRho
  have hCore := diagonals_at_zero_gap (c := rho) (m := 1) zero_lt_one hCap
  let s := Real.sqrt 2/2
  have hs : s^2 = 1/2 := half_sqrt_two_sq
  have hGap : |(0:ℝ)| < 1 := by simp
  have h1 := normalized_anchor_hessian_formula rho 1 0 s 0 zero_lt_one hGap hCap
  have h2 := normalized_anchor_hessian_formula rho 1 0 0 s zero_lt_one hGap hCap
  have ha : (1-(0:ℝ),1+0) = ((1,1):ℝ × ℝ) := by simp
  rw [ha] at h1 h2
  have hMean : (s-0,s+0) = meanDirection := by simp [s,meanDirection]
  have hAnti : (0-s,0+s) = gapDirection := by simp [s,gapDirection]
  rw [hMean] at h1
  rw [hAnti] at h2
  apply sub_pos.mpr
  rw [h1,h2]
  unfold hessianQuadraticNumerator
  simp only [hs,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,zero_add]
  have hDen : 0 < D rho 1 0 := by
    unfold D
    simp [sub_pos.mpr hRho]
  have h1 : (1/2:ℝ)*gapEntry (rho*1) (0/1)/D rho 1 0 = gapDiagonal rho 1 0 := by
    unfold gapDiagonal
    field_simp [hDen.ne']
  have h2 : (1/2:ℝ)*meanEntry (rho*1) (0/1)/D rho 1 0 = meanDiagonal rho 1 0 := by
    unfold meanDiagonal
    field_simp [hDen.ne']
  change (1/2:ℝ)*gapEntry (rho*1) (0/1)/D rho 1 0 <
    (1/2:ℝ)*meanEntry (rho*1) (0/1)/D rho 1 0
  rwa [h1,h2]

/-- The actual fixed-depth Hessian has a nonzero signed tilt and a fourth-order gain. -/
theorem signed_directional_gain :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c,w,x,d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho z : ℝ}, anchorRadialNumerator rho = 0 → 0 < z →
      let u : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
      let v : ℝ × ℝ := (-(Real.sqrt 2/2),Real.sqrt 2/2)
      let x (t : ℝ) : ℝ × ℝ := (1-2*(t*z),1)
      let H (t : ℝ) (d : ℝ × ℝ) := readH (rho,t^5,x t,d)
      let A t := H t u
      let Q t := H t v
      let B t := (H t (0,1)-H t (1,0))/2
      let G := readH (rho,0,(1,1),u)-readH (rho,0,(1,1),v)
      let K := rho*(-76+106*rho-72*rho^2)*z^2/(2*(1-rho)^2)
      let L t := sInf ((fun p : ℝ × ℝ => H t (p.1 • u+p.2 • v)) ''
        {p : ℝ × ℝ | euclideanSquare p = 1})
      0 < G ∧ K < 0 ∧
        Tendsto (fun t => A t-Q t) (𝓝[>] 0) (𝓝 G) ∧
        Tendsto (fun t => B t/t^2) (𝓝[>] 0) (𝓝 K) ∧
        Tendsto (fun t => (Q t-L t)/t^4) (𝓝[>] 0) (𝓝 (K^2/G)) ∧
        ∃ a b : ℝ → ℝ,
          (∀ᶠ t in 𝓝[>] 0, x t ∈ depthTriangle 1 ∧ 0 < b t ∧
            euclideanSquare (a t,b t) = 1 ∧ H t (a t • u+b t • v) = L t) ∧
          Tendsto (fun t => a t/t^2) (𝓝[>] 0) (𝓝 (-K/G)) := by
  intro readH rho z hRoot hz u v x H A Q B G K L
  obtain ⟨_,hInterval,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  have hc : rho ∈ Icc 0 1 := ⟨hr.1.le,hr.2.le⟩
  have hG : 0 < G := positive_collision_separation hr.2
  have hK : K < 0 := by
    have hSlope : -76+106*rho-72*rho^2 < 0 := by
      nlinarith only [sq_nonneg (rho-53/72)]
    have hDen : 0 < 2*(1-rho)^2 := mul_pos (by norm_num) (pow_pos (sub_pos.mpr hr.2) 2)
    apply div_neg_of_neg_of_pos _ hDen
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr.1 hSlope) (pow_pos hz 2)
  let D t := A t-Q t
  have hD : Tendsto D (𝓝[>] 0) (𝓝 G) :=
    (actual_diagonal_limit hr hz mean_direction_unit).sub
      (actual_diagonal_limit hr hz gap_direction_unit)
  have hMix : Tendsto (fun t => B t/t^2) (𝓝[>] 0) (𝓝 K) :=
    actual_mixed_quadratic_limit hr hRoot hz
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hDPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < D t :=
    hD.eventually (Ioi_mem_nhds hG)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hh := hMix.mul (ht.pow 2)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hPos] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
  let r t := Real.sqrt ((D t)^2+4*(B t)^2)
  let E t := 2*(B t)^2/(r t+D t)
  let s t := Real.sqrt ((B t)^2+(D t+E t)^2)
  let a t := -B t/s t
  let b t := (D t+E t)/s t
  have hR : Tendsto r (𝓝[>] 0) (𝓝 G) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hD.pow 2).add ((tendsto_const_nhds (x := (4:ℝ))).mul (hB.pow 2)))
    change Tendsto r (𝓝[>] 0) (𝓝 (Real.sqrt (G^2+4*(0:ℝ)^2))) at hh
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,
      Real.sqrt_sq hG.le] using hh
  have hDen : G+G ≠ 0 := (add_pos hG hG).ne'
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (2:ℝ))).mul (hB.pow 2)).div (hR.add hD) hDen
    change Tendsto E (𝓝[>] 0) (𝓝 (2*(0:ℝ)^2/(G+G))) at hh
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div] using hh
  have hS : Tendsto s (𝓝[>] 0) (𝓝 G) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hB.pow 2).add ((hD.add hE).pow 2))
    have hValue : Real.sqrt ((0:ℝ)^2+(G+0)^2) = G := by
      simp [Real.sqrt_sq hG.le]
    rw [hValue] at hh
    exact hh
  have hOpt : ∀ᶠ t in 𝓝[>] (0:ℝ), x t ∈ depthTriangle 1 ∧ 0 < b t ∧
      euclideanSquare (a t,b t) = 1 ∧ H t (a t • u+b t • v) = L t ∧ L t = Q t-E t := by
    filter_upwards [hDPos,recovery_depths_eventually hz] with t hdt hxt
    have hq : Q t < A t := sub_pos.mp hdt
    obtain ⟨_,hb,hUnit,hEq,hMin⟩ := exact_directional_minimum (B := B t) hq
    have hBasis (p q : ℝ) : H t (p • u+q • v) =
        A t*p^2+2*B t*p*q+Q t*q^2 :=
      recovery_basis_quadratic (w := t^5) hc hxt p q
    have hUnit' : euclideanSquare (a t,b t) = 1 := hUnit
    have hValue : H t (a t • u+b t • v) = Q t-E t :=
      (hBasis (a t) (b t)).trans hEq
    have hLeast : IsLeast ((fun p : ℝ × ℝ => H t (p.1 • u+p.2 • v)) ''
        {p : ℝ × ℝ | euclideanSquare p = 1}) (Q t-E t) := by
      refine ⟨⟨(a t,b t),hUnit',hValue⟩,?_⟩
      rintro _ ⟨⟨p,q⟩,hpq,rfl⟩
      exact (hMin p q hpq).trans_eq (hBasis p q).symm
    have hL : L t = Q t-E t := hLeast.csInf_eq
    exact ⟨hxt,hb,hUnit',hValue.trans hL.symm,hL⟩
  have hGain : Tendsto (fun t => (Q t-L t)/t^4) (𝓝[>] 0) (𝓝 (K^2/G)) := by
    have hh := ((tendsto_const_nhds (x := (2:ℝ))).mul (hMix.pow 2)).div (hR.add hD) hDen
    have hLimit : 2*K^2/(G+G) = K^2/G := by field_simp [hG.ne']; ring
    rw [hLimit] at hh
    refine hh.congr' ?_
    filter_upwards [hOpt,hDPos,hPos] with t hOpt hdt ht
    have hRT : 0 < r t+D t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hdt
    rw [hOpt.2.2.2.2,sub_sub_cancel]
    dsimp [E]
    field_simp [hRT.ne',ht.ne']
    <;> ring
  refine ⟨hG,hK,hD,hMix,hGain,a,b,hOpt.mono (fun t h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩),?_⟩
  refine (hMix.neg.div hS hG.ne').congr' ?_
  filter_upwards [] with t
  dsimp [a]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
