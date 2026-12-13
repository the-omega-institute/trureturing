/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Absolute fourth-order corrections at the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-! Optimize the normalized Hessian on the depth boundary and transfer its expansion. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit

private theorem reduced_value_derivatives {f : ℝ × ℝ → ℝ} {z : ℝ} {y : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f (0, z)) (hy0 : y 0 = z) (hy : ContDiffAt ℝ 2 y 0)
    (hY : ∀ᶠ t in 𝓝 0, gapDerivative f (t, y t) = 0)
    (hY' : HasDerivAt y (-fderiv ℝ (gapDerivative f) (0, z) (1, 0) /
      gapDerivative (gapDerivative f) (0, z)) 0) :
    let W (t : ℝ) := f (t, y t)
    let cross := fderiv ℝ (gapDerivative f) (0, z) (1, 0)
    ContDiffAt ℝ 2 W 0 ∧ deriv W 0 = timeDerivative f (0, z) ∧
      iteratedDeriv 2 W 0 =
        fderiv ℝ (timeDerivative f) (0, z) (1, 0) -
          cross^2 / gapDerivative (gapDerivative f) (0, z) := by
  intro W cross
  let x (t : ℝ) := (t, y t)
  let a : ℝ × ℝ := (0, z)
  have hx0 : x 0 = a := by simp [x, a, hy0]
  have hx : ContDiffAt ℝ 2 x 0 := contDiffAt_id.prodMk hy
  have hW : ContDiffAt ℝ 2 W 0 := by
    have hF : ContDiffAt ℝ 2 f (x 0) := hx0.symm ▸ hf.of_le (by norm_num)
    exact hF.comp 0 hx
  have hFNear : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 3 f (x t) := by
    have hh := hx.continuousAt.tendsto
    rw [hx0] at hh
    exact hh.eventually (hf.eventually (by norm_num))
  have hFirst : deriv W =ᶠ[𝓝 0] (fun t => timeDerivative f (x t)) := by
    filter_upwards [hFNear, hy.eventually (by norm_num), hY] with t hfAt hyAt hDt
    have hPath : HasDerivAt x (1, deriv y t) t :=
      (hasDerivAt_id t).prodMk (hyAt.differentiableAt (by norm_num)).hasDerivAt
    have hd := ((hfAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hPath).deriv
    change deriv W t = _ at hd
    change deriv W t = fderiv ℝ f (x t) (1, 0)
    rw [hd, show ((1, deriv y t) : ℝ × ℝ) = (1, 0) + deriv y t • (0, 1) by
      apply Prod.ext <;> simp, map_add, map_smul, smul_eq_mul]
    change _ + deriv y t * gapDerivative f (t, y t) = _
    rw [hDt, mul_zero, add_zero]
  refine ⟨hW, ?_ , ?_⟩
  · have h0 := hFirst.eq_of_nhds
    change deriv W 0 = timeDerivative f (x 0) at h0
    rwa [hx0] at h0
  have hT : ContDiffAt ℝ 2 (timeDerivative f) a :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hPath : HasDerivAt x (1, -cross / gapDerivative (gapDerivative f) a) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hY'
  have hAt : HasFDerivAt (timeDerivative f) (fderiv ℝ (timeDerivative f) a) (x 0) :=
    hx0.symm ▸ (hT.differentiableAt (by norm_num)).hasFDerivAt
  have hSecond := (hAt.comp_hasDerivAt 0 hPath).deriv
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hFirst.deriv_eq]
  change deriv ((timeDerivative f) ∘ x) 0 = _
  rw [hSecond, show ((1, -cross / gapDerivative (gapDerivative f) a) : ℝ × ℝ) =
      (1, 0)+(-cross / gapDerivative (gapDerivative f) a) • (0, 1) by
      apply Prod.ext <;> simp, map_add, map_smul, smul_eq_mul]
  have hdf := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hTime (v : ℝ × ℝ) : fderiv ℝ (timeDerivative f) a v =
      fderiv ℝ (fderiv ℝ f) a v (1, 0) := by
    unfold timeDerivative
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp [a]
  have hGap (v : ℝ × ℝ) : fderiv ℝ (gapDerivative f) a v =
      fderiv ℝ (fderiv ℝ f) a v (0, 1) := by
    unfold gapDerivative
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp [a]
  have hCross : fderiv ℝ (timeDerivative f) a (0, 1) = cross := by
    rw [hTime]
    change _ = fderiv ℝ (gapDerivative f) a (1, 0)
    rw [hGap]
    exact hf.isSymmSndFDerivAt (by norm_num [minSmoothness]) (0, 1) (1, 0)
  rw [hCross]
  change fderiv ℝ (timeDerivative f) a (1, 0) +
    (-cross / gapDerivative (gapDerivative f) a) * cross = _
  ring

private theorem quadratic_value_limit {W : ℝ → ℝ} (hW : ContDiffAt ℝ 2 W 0) :
    Tendsto (fun t : ℝ => (W t - W 0 - t * deriv W 0) / t^2) (𝓝[>] 0)
      (𝓝 (iteratedDeriv 2 W 0 / 2)) := by
  obtain ⟨u, hu, hU⟩ := hW.contDiffOn le_rfl (by norm_num)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hu
  let s := Metric.ball (0:ℝ) ε
  have h0 : (0:ℝ) ∈ s := Metric.mem_ball_self hε
  have hS : ContDiffOn ℝ 2 W s := hU.mono hBall
  have hConvex : Convex ℝ s := convex_ball _ _
  have hUnique : UniqueDiffOn ℝ s := Metric.isOpen_ball.uniqueDiffOn
  have hNeighborhood : 𝓝[>] (0 : ℝ) ≤ 𝓝[s] 0 :=
    nhdsWithin_le_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε))
  have h := (taylor_tendsto hConvex h0 hS).mono_left hNeighborhood
  have h₁ : iteratedDerivWithin 1 W s 0 = deriv W 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique (hW.of_le (by norm_num)) h0, iteratedDeriv_one]
  have h₂ : iteratedDerivWithin 2 W s 0 = iteratedDeriv 2 W 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique hW h0
  have hPoly (t : ℝ) : taylorWithinEval W 2 s 0 t =
      W 0+t*deriv W 0+t^2*(iteratedDeriv 2 W 0/2) := by
    rw [show (2:ℕ) = 1+1 by decide, taylorWithinEval_succ]
    rw [show taylorWithinEval W 1 s 0 t = taylorWithinEval W 0 s 0 t + _ from taylorWithinEval_succ W 0 s 0 t, taylor_within_zero_eval]
    norm_num [h₁, h₂, smul_eq_mul]
    ring
  have hAll := h.add (tendsto_const_nhds (x := iteratedDeriv 2 W 0/2))
  rw [zero_add] at hAll
  apply hAll.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  rw [hPoly]
  have ht' : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  simp only [sub_zero, smul_eq_mul]
  field_simp [ht']
  ring

/-- The normalized anti-diagonal Hessian on the depth boundary, extended to zero time. -/
private theorem transfer_local_minimum {c z : ℝ} (hc : c ∈ Ioo 0 1) (hRoot : anchorRadialNumerator c = 0)
    (hz : 0 < z)
    {y r q : ℝ → ℝ} (hy : Tendsto y (𝓝 0) (𝓝 z))
    {ε : ℝ} (hε : 0 < ε)
    (hMin : ∀ᶠ t in 𝓝 0, ∀ a ∈ Ioo (z-ε) (z+ε), boundaryProfile c (t, y t) ≤ boundaryProfile c (t, a))
    (hr : Tendsto r (𝓝[>] 0) (𝓝 z)) (hq : Tendsto q (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t in 𝓝[>] 0, depths (t, r t, q t) ∈ depthTriangle 1) :
    let H (t : ℝ) (x : ℝ × ℝ) := lineHessian (normalizeCost 1 0 (t^5) c) x gapDirection
    let IAnti (t : ℝ) := sInf (H t '' depthTriangle 1)
    (∀ᶠ t in 𝓝[>] 0, H t (depths (t, r t, q t)) < IAnti t + t^5) →
    ∀ᶠ t in 𝓝[>] 0, 0 ≤ H t (depths (t, y t, y t)) - IAnti t ∧
      H t (depths (t, y t, y t)) - IAnti t ≤ t^5 := by
  intro H IAnti hApprox
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hYR : Tendsto y (𝓝[>] 0) (𝓝 z) := hy.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ t in 𝓝[>] 0, t*y t < 1/2 := by
    have hh := hT.mul hYR
    simp only [zero_mul] at hh
    exact hh.eventually (Iio_mem_nhds (by norm_num))
  have hTrial : ∀ᶠ t in 𝓝[>] 0, depths (t, y t, y t) ∈ depthTriangle 1 := by
    filter_upwards [hPos, hYR.eventually (Ioi_mem_nhds hz), hSmall] with t ht hyPos hs
    have hty := mul_pos ht hyPos
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [depths] <;> linarith only [hty, hs]
  have hDepthPath := hT.prodMk_nhds (hr.prodMk_nhds hq)
  have hModel := hDepthPath.eventually (actual_boundary_comparison hRoot hz)
  have hRL := hr.eventually (Ioo_mem_nhds (show z-ε < z by linarith) (show z < z+ε by linarith))
  obtain ⟨_, hBdd, _, _, _⟩ := GlobalDirectionGain.directional_approximation hc hRoot
  filter_upwards [hPos, hTrial, hFeas, hModel, hRL, hApprox, hMin.filter_mono nhdsWithin_le_nhds]
    with t ht htTrial htFeas htModel htRL htApprox htMin
  have hYle : IAnti t ≤ H t (depths (t, y t, y t)) :=
    csInf_le (hBdd t ht) ⟨_, htTrial, rfl⟩
  have ⟨hEdge, hStrict⟩ := htModel ht htFeas
  have hqr : r t ≤ q t := by
    have hUpper := htFeas.2.2
    change 1-t*q t+t*r t ≤ 1 at hUpper
    exact le_of_mul_le_mul_left (by linarith only [hUpper] : t*r t ≤ t*q t) ht
  have hCompare : H t (depths (t, r t, r t)) ≤ H t (depths (t, r t, q t)) := by
    rcases lt_or_eq_of_le hqr with hlt | heq
    · exact (hStrict hlt).le
    · rw [← heq]
  have hMinEdge := htMin (r t) htRL
  change normalizedHessian c (t, y t, y t) ≤ normalizedHessian c (t, r t, r t) at hMinEdge
  rw [normalized_matches_hessian hRoot ht htTrial, normalized_matches_hessian hRoot ht hEdge] at hMinEdge
  have hK := (div_le_div_iff_of_pos_right (pow_pos ht 2)).mp hMinEdge
  exact ⟨sub_nonneg.mpr hYle, by dsimp [H] at *; linarith only [hK, hCompare, htApprox]⟩

open AllPathWeakGap ProfileHalfGap FiniteScaleWeakGapLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
  (directional_approximation near_minimizer_ratios)

/-- Absolute fourth-order coefficients for the anti-diagonal and joint depth infima. -/
theorem quartic_depth_infima :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    let P := sInf (F '' Ioi 0)
    let H (t : ℝ) (x d : ℝ × ℝ) := readH (rho, t^5, x, d)
    let I (t : ℝ) := sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => H t p.1 p.2) '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t x gapDirection) '' depthTriangle 1)
    let G := H 0 (1, 1) meanDirection - H 0 (1, 1) gapDirection
    0 < G ∧ ∃ z > 0, F z = P ∧
      (∀ r > 0, F r = P → r = z) ∧ 2*(A+D)*z^5 = 3*b ∧
      let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        - deriv (leadingGap rho) 1 / z^2
      let K := -2*D*z^2
      let S := boundaryProfile rho
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      let Q := (fderiv ℝ (timeDerivative S) (0, z) (1, 0) -
        M^2 / (2*(A+D)+12*b/z^5))/2
      (∀ r > 0, timeDerivative S (0, r) =
        -r^3*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1) -
          deriv (leadingGap rho) 1/r^2) ∧
      fderiv ℝ (gapDerivative S) (0, z) (1, 0) = M ∧ K < 0 ∧ Q-K^2/G < Q ∧
      Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 Q) ∧
      Tendsto (fun t => (I t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 (Q-K^2/G)) := by
  intro readH rho hRoot A D b F P H I IAnti G
  obtain ⟨_, hInterval, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1, hInterval.2.trans (by norm_num)⟩
  let A₀ := (30*rho^2-33*rho+36)/(1-rho)
  let D₀ := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  have hA : A = A₀ := by simp [A, A₀, anchorScaleCoefficient]
  have hD : D = D₀ := by
    obtain ⟨_, hLimit⟩ := critical_radial_quadratic_coefficient (m := 1) hrho.1 zero_lt_one
      (by simpa using hrho.2) (by simpa using hRoot)
    have hCont : ContinuousAt (radialCoefficient rho rho) 1 := by
      have hPos : 0 < 1-rho := sub_pos.mpr hrho.2
      unfold radialCoefficient U
      fun_prop (disch := simp [hPos.ne', hrho.1.ne'])
    exact tendsto_nhds_unique hCont.tendsto (by simpa only [mul_one, one_pow] using hLimit)
  have hD₀ : 0 < D := by
    rw [hD]
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    exact div_pos (mul_pos hrho.1 hn)
      (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hrho.2) 2))
  obtain ⟨y, hy, C, hC, eta, hEta, hLoc⟩ := (finite_scale_weak_gap_localization hRoot).2
  let z := y 0
  have hz : 0 < z := (hy 0).1
  have hP : 0 < P := by
    simpa only [P, F, hA, hD, b, A₀, D₀] using (hy 0).2.1
  have hzMin : F z = P := by
    simpa only [P, F, hA, hD, b, A₀, D₀, z] using (hy 0).2.2
  have hApos : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
  have hbpos : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨u, hu, _, _⟩ := centered_profile_optimizer hApos hbpos hD₀
  have huP : F (u 0) = P := (hu 0).2.2.1
  have hUniqueMin (v : ℝ) (hv : 0 < v) (hMin : F v = P) : v = u 0 := by
    have hh : A*(v-u 0)^2 ≤ F v - F (u 0) := (hu 0).2.2.2.1 v hv
    rw [hMin, huP, sub_self] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hApos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  have hzEq := hUniqueMin z hz hzMin
  have hBalance : 2*(A+D)*z^5 = 3*b := by
    have hBal := (hu 0).2.1
    change 2*(u 0)^4*(A*u 0+D*max 0 (u 0-0)) = 3*b at hBal
    rw [← hzEq, sub_zero, max_eq_right hz.le] at hBal
    linear_combination hBal
  let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
    - deriv (leadingGap rho) 1 / z^2
  obtain ⟨hJointBdd, hAntiBdd, x, _, hApprox⟩ := directional_approximation hrho hRoot
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨hG, zGain, hzGain, hzGainMin, _, hRel⟩ := GlobalDirectionGain.global_directional_gain hRoot
  have hzGainMin' : F zGain = P := by
    simpa only [F, P, hA, hD, A₀, D₀, b] using hzGainMin
  have hGainEq := (hUniqueMin zGain hzGain hzGainMin').trans hzEq.symm
  let K := -2*D*z^2
  have hRelative : Tendsto (fun t => (IAnti t - I t)/t^4) (𝓝[>] 0) (𝓝 (K^2/G)) := by
    rw [hGainEq] at hRel
    have hK : rho * (-76 + 106 * rho - 72 * rho^2) * z^2 /
        (2 * (1-rho)^2) = K := by
      dsimp [K]
      rw [hD]
      dsimp [D₀]
      field_simp [sub_ne_zero.mpr hrho.2.ne']
      ring
    rw [← hK]
    exact hRel
  have hSmall (n : ℕ) (hn : n ≠ 0) : Tendsto
      (fun t => (IAnti t-I t)/t^4 * t^n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn] using hRelative.mul (hT.pow n)
  let p t := (x t, gapDirection)
  have hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections :=
    hPos.mono fun t ht => ⟨(hApprox t ht).1, gap_direction_unit⟩
  let delta t := t + (H t (x t) gapDirection - I t)/(t^2 * P)
  have hDelta : Tendsto delta (𝓝[>] 0) (𝓝 0) := by
    have hZero : Tendsto (fun t => t + ((IAnti t-I t)/t^4*t^2+t^3)/P) (𝓝[>] 0) (𝓝 0) := by
      simpa using hT.add (((hSmall 2 (by decide)).add (hT.pow 3)).div_const P)
    apply squeeze_zero' _ _ hZero
    · filter_upwards [hPos, hp] with t ht hpt
      have hLe : I t ≤ H t (x t) gapDirection := csInf_le (hJointBdd t ht) ⟨p t, hpt, rfl⟩
      exact add_nonneg ht.le (div_nonneg (sub_nonneg.mpr hLe) (by positivity))
    · filter_upwards [hPos] with t ht
      have hApp : H t (x t) gapDirection < IAnti t + t^5 := (hApprox t ht).2.2.1
      have hDen : 0 < t^2 * P := by positivity
      have hEq : ((IAnti t-I t)/t^4*t^2+t^3)/P =
          (IAnti t+t^5-I t)/(t^2*P) := by field_simp [ht.ne', hP.ne']; ring
      rw [hEq]
      have hNum : H t (x t) gapDirection - I t ≤ IAnti t + t^5 - I t :=
        sub_le_sub_right hApp.le _
      exact add_le_add_right (div_le_div_of_nonneg_right hNum hDen.le) t
  have hLocal (t : ℝ) (ht : 0 < t) (sample : (ℝ × ℝ) × (ℝ × ℝ))
      (hs : sample ∈ cappedUnitDirections) :
      t + (H t sample.1 sample.2-I t)/(t^2*P) < eta →
        |(sample.1.2-sample.1.1)/2/(t*z)-1| + |(sample.1.1+sample.1.2)/2-(1-t*z)|/(t*z)
          ≤ C * Real.sqrt (t + (H t sample.1 sample.2-I t)/(t^2*P)) := by
    have h := hLoc hrho ht (show (0:ℝ) ∈ Icc 0 1 by norm_num) sample hs
    simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add,
      max_eq_right (hy 0).1.le, mul_zero, sub_zero, mul_one] at h
    simpa only [P, F, hA, hD, b, A₀, D₀, z, H, I] using (fun hn => (h hn).1)
  have hRatios := near_minimizer_ratios hz hEta hp hLocal hDelta
  let r t := ((x t).2-(x t).1)/2/t
  let q t := (1-((x t).1+(x t).2)/2)/t
  have hDepths : (fun t => depths (t, r t, q t)) =ᶠ[𝓝[>] 0] x := by
    filter_upwards [hPos] with t ht
    apply Prod.ext <;> dsimp [depths, q, r] <;> field_simp [ht.ne'] <;> ring
  have hFeas : ∀ᶠ t in 𝓝[>] 0, depths (t, r t, q t) ∈ depthTriangle 1 := by
    filter_upwards [hPos, hDepths] with t ht hx
    rw [hx]
    exact (hApprox t ht).1
  let S := boundaryProfile rho
  have hSmooth : ContDiffAt ℝ 3 S (0, z) := boundary_smooth hrho hz
  have hSecond : gapDerivative (gapDerivative S) (0, z) = 2*(A+D)+12*b/z^5 :=
    (boundary_slice_derivative hrho hz).2
  let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
    + 2*deriv (leadingGap rho) 1/z^3
  have hMixed : fderiv ℝ (gapDerivative S) (0, z) (1, 0) = M :=
    boundary_mixed_derivative hrho hRoot hz
  obtain ⟨m, hm0, hm, hmStat, hmDerivExplicit, ε, hε, hMin⟩ :=
    radial_stationary_branch hRoot hz hBalance
  have hmDeriv : HasDerivAt m (-fderiv ℝ (gapDerivative S) (0,z) (1,0) /
      gapDerivative (gapDerivative S) (0,z)) 0 := by
    simpa only [hMixed, hSecond] using hmDerivExplicit
  have hmT : Tendsto m (𝓝 0) (𝓝 z) := by
    rw [← hm0]
    exact hm.continuousAt.tendsto
  have hApproximates : ∀ᶠ t in 𝓝[>] 0, H t (depths (t, r t, q t)) gapDirection < IAnti t + t^5 := by
    filter_upwards [hPos, hDepths] with t ht hx
    rw [hx]
    exact (hApprox t ht).2.2.1
  have hWeakMin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a ∈ Ioo (z-ε) (z+ε),
      S (t, m t) ≤ S (t, a) := hMin.mono fun t ht a ha => by
        by_cases hn : a = m t
        · rw [hn]
        · exact (ht a ha hn).le
  have hValue := transfer_local_minimum hrho hRoot hz hmT hε hWeakMin
    hRatios.1 hRatios.2 hFeas hApproximates
  let W (t : ℝ) := S (t, m t)
  obtain ⟨hW, hW₁, hW₂⟩ := reduced_value_derivatives hSmooth hm0 hm hmStat hmDeriv
  have hW₀ : W 0 = P := by
    dsimp only [W, S, boundaryProfile]
    rw [hm0, normalized_zero_time hrho, ← hzMin]
    simp only [F, A, D, b, centeredProfile, sub_zero, neg_zero, max_eq_right hz.le, max_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    ring
  have hNormalized : ∀ᶠ t in 𝓝[>] 0,
      H t (depths (t, m t, m t)) gapDirection = diagonalCurvature rho 1 + t^2 * W t := by
    have hM : Tendsto m (𝓝[>] 0) (𝓝 z) := hmT.mono_left nhdsWithin_le_nhds
    have hSmall := (hT.mul hM).eventually (Iio_mem_nhds (show 0*z < 1/2 by norm_num))
    filter_upwards [hPos, hM.eventually (Ioi_mem_nhds hz), hSmall] with t ht hMt hLt
    have htM := mul_pos ht (show 0 < m t from hMt)
    have hFeasM : depths (t, m t, m t) ∈ depthTriangle 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> dsimp [depths] at * <;> linarith only [htM, hLt]
    have hEq := normalized_matches_hessian hRoot ht hFeasM
    change W t = (H t (depths (t, m t, m t)) gapDirection-diagonalCurvature rho 1)/t^2 at hEq
    field_simp [ht.ne'] at hEq
    linarith only [hEq]
  have hErr : Tendsto (fun t => (H t (depths (t, m t, m t)) gapDirection - IAnti t)/t^4)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hT
    · filter_upwards [hPos, hValue] with t ht hv
      exact div_nonneg hv.1 (pow_nonneg ht.le 4)
    · filter_upwards [hPos, hValue] with t ht hv
      apply (div_le_iff₀ (pow_pos ht 4)).2
      exact hv.2.trans_eq (by ring)
  let Q := (fderiv ℝ (timeDerivative S) (0, z) (1, 0) - M^2 / (2*(A+D)+12*b/z^5))/2
  have hTaylor : Tendsto (fun t => (W t - P - t * deriv W 0)/t^2) (𝓝[>] 0) (𝓝 Q) := by
    have h := quadratic_value_limit (W := W) hW
    change iteratedDeriv 2 W 0 = _ at hW₂
    rw [hW₀, hW₂, hSecond, hMixed] at h
    exact h
  have hAnti : Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2*P -
      t^3 * deriv W 0)/t^4) (𝓝[>] 0) (𝓝 Q) := by
    have h := hTaylor.sub hErr
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hPos, hNormalized] with t ht htN
    rw [htN]
    field_simp [ht.ne']
    ring
  have hWL : deriv W 0 = L := hW₁.trans (boundary_time_profile hrho hRoot hz)
  rw [hWL] at hAnti
  have hKneg : K < 0 := by
    dsimp [K]
    exact mul_neg_of_neg_of_pos (by linarith only [hD₀]) (pow_pos hz 2)
  have hPosGain : 0 < K^2/G := div_pos (sq_pos_of_ne_zero hKneg.ne) hG
  refine ⟨hG, z, hz, hzMin, fun r hr hP => (hUniqueMin r hr hP).trans hzEq.symm,
    hBalance, fun r hr => boundary_time_profile hrho hRoot hr, hMixed, hKneg, sub_lt_self _ hPosGain, hAnti, ?_⟩
  apply (hAnti.sub hRelative).congr'
  filter_upwards [] with t
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
