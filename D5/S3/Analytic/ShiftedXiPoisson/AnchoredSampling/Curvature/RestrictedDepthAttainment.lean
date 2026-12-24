/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Unique global attainment and displacement at small positive scales. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization

/-! A uniform sublevel comparison for the restricted weak-gap objective. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open AllPathWeakGap ProfileHalfGap FiniteScaleWeakGapLocalization GlobalDirectionGain

private theorem uniform_normalized_depths {z C η : ℝ} {δ : ℝ → ℝ}
    (hz : 0 < z) (hC : 0 ≤ C) (hη : 0 < η)
    (hδ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (valid : ℝ → (ℝ × ℝ) → Prop)
    (e : ℝ → (ℝ × ℝ) → ℝ)
    (hBound : ∀ t > 0, ∀ x, valid t x → e t x ≤ δ t)
    (hLoc : ∀ t > 0, ∀ x, valid t x → e t x < η →
      |(x.2 - x.1) / 2 / (t*z) - 1| +
        |(x.1 + x.2)/2 - (1-t*z)| / (t*z) ≤ C * Real.sqrt (e t x)) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, valid t x →
      |(x.2-x.1)/2/t-z| < ε ∧ |(1-(x.1+x.2)/2)/t-z| < ε := by
  intro ε hε
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hδ
  have hTo : Tendsto (fun t => z * (C * Real.sqrt (δ t))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := z)).mul ((tendsto_const_nhds (x := C)).mul hSqrt)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [htpos, hδ.eventually (Iio_mem_nhds hη), hTo.eventually (Iio_mem_nhds hε)]
    with t ht hdt hsmall x hx
  let g := (x.2 - x.1) / 2
  let m := (x.1 + x.2) / 2
  have he := hBound t ht x hx
  have h := (hLoc t ht x hx (he.trans_lt hdt)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hC)
  change |g/(t*z)-1| + |m-(1-t*z)|/(t*z) ≤ _ at h
  have hg : |g/(t*z)-1| ≤ C * Real.sqrt (δ t) :=
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (mul_pos ht hz).le)).trans h
  have hm : |m-(1-t*z)|/(t*z) ≤ C * Real.sqrt (δ t) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans h
  change |g/t-z| < ε ∧ |(1-m)/t-z| < ε
  constructor
  · rw [show g/t-z = z*(g/(t*z)-1) by field_simp [ht.ne', hz.ne'], abs_mul, abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left hg hz.le).trans_lt hsmall
  · rw [show (1-m)/t-z = z*(-(m-(1-t*z))/(t*z)) by field_simp [ht.ne', hz.ne']; ring,
      abs_mul, abs_of_pos hz, abs_div, abs_neg, abs_of_pos (mul_pos ht hz)]
    exact (mul_le_mul_of_nonneg_left hm hz.le).trans_lt hsmall

private theorem exact_minimum_of_strict_sublevel_comparison {X : Type*} {s : Set X}
    {f : X → ℝ} {y : X} (hy : y ∈ s) (hbounded : BddBelow (f '' s))
    {ε : ℝ} (hε : 0 < ε)
    (hcompare : ∀ x ∈ s, f x < sInf (f '' s) + ε → x ≠ y → f y < f x) :
    f y = sInf (f '' s) ∧ ∀ x ∈ s, x ≠ y → f y < f x := by
  have hle : sInf (f '' s) ≤ f y := csInf_le hbounded ⟨y, hy, rfl⟩
  have heq : f y = sInf (f '' s) := by
    apply le_antisymm _ hle
    by_contra! hlt
    have hthreshold : sInf (f '' s) < min (f y) (sInf (f '' s) + ε) :=
      lt_min hlt (lt_add_of_pos_right _ hε)
    have hnonempty : (f '' s).Nonempty := ⟨f y, y, hy, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hbelow⟩ := exists_lt_of_csInf_lt hnonempty hthreshold
    have hxy : x ≠ y := by
      intro h
      subst x
      exact (not_lt_of_ge (min_le_left _ _)) hbelow
    exact (not_lt_of_ge (hbelow.le.trans (min_le_left _ _))) <|
      hcompare x hx (hbelow.trans_le (min_le_right _ _)) hxy
  refine ⟨heq, ?_⟩
  intro x hx hxy
  by_cases hNear : f x < sInf (f '' s) + ε
  · exact hcompare x hx hNear hxy
  · rw [heq]
    exact (lt_add_of_pos_right _ hε).trans_le (le_of_not_gt hNear)

/-- The actual anti-diagonal infimum has a unique feasible minimizer at small positive scales. -/
theorem restricted_depth_attainment :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    let P := sInf (F '' Ioi 0)
    let H (t : ℝ) (x : ℝ × ℝ) := readH (rho, t^5, x, gapDirection)
    ∃ z > 0, F z = P ∧ ∃ m : ℝ → ℝ,
      m 0 = z ∧ ContDiffAt ℝ 2 m 0 ∧
      (∀ᶠ t in 𝓝 0, fderiv ℝ (boundaryProfile rho) (t, m t) (0, 1) = 0) ∧
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      HasDerivAt m (-M / (2*(A+D)+12*b/z^5)) 0 ∧
      ∀ᶠ t in 𝓝[>] 0, let x := depths (t, m t, m t)
      x ∈ depthTriangle 1 ∧ H t x = sInf (H t '' depthTriangle 1) ∧
        ∀ v ∈ depthTriangle 1, v ≠ x → H t x < H t v := by
  intro readH rho hRoot A D b F P H
  let IAnti (t : ℝ) := sInf (H t '' depthTriangle 1)
  let I (t : ℝ) := sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (normalizeCost 1 0 (t^5) rho) p.1 p.2) '' cappedUnitDirections)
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
  obtain ⟨_, hAntiBdd, _, _, _⟩ := directional_approximation hrho hRoot
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨_, zGain, _, _, _, hRel⟩ := GlobalDirectionGain.global_directional_gain hRoot
  let gain := rho * (-76 + 106 * rho - 72 * rho^2) * zGain^2 / (2 * (1-rho)^2)
  let separation := lineHessian (normalizeCost 1 0 0 rho) (1,1) meanDirection -
    lineHessian (normalizeCost 1 0 0 rho) (1,1) gapDirection
  have hRelative : Tendsto (fun t => (IAnti t - I t)/t^4) (𝓝[>] 0) (𝓝 (gain^2/separation)) := by
    simpa [gain, separation, IAnti, I, H, meanDirection, gapDirection] using hRel
  have hSmall : Tendsto (fun t => (IAnti t-I t)/t^4 * t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hRelative.mul (hT.pow 2)
  have hLocal (t : ℝ) (ht : 0 < t) (sample : (ℝ × ℝ) × (ℝ × ℝ))
      (hs : sample ∈ cappedUnitDirections) :
      t + (lineHessian (normalizeCost 1 0 (t^5) rho) sample.1 sample.2-I t)/(t^2*P) < eta →
        |(sample.1.2-sample.1.1)/2/(t*z)-1| + |(sample.1.1+sample.1.2)/2-(1-t*z)|/(t*z)
          ≤ C * Real.sqrt (t + (lineHessian (normalizeCost 1 0 (t^5) rho) sample.1 sample.2-I t)/(t^2*P)) := by
    have h := hLoc hrho ht (show (0:ℝ) ∈ Icc 0 1 by norm_num) sample hs
    simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add,
      max_eq_right (hy 0).1.le, mul_zero, sub_zero, mul_one] at h
    simpa only [P, F, hA, hD, b, A₀, D₀, z, H, I] using (fun hn => (h hn).1)
  obtain ⟨_, _, _, _, _, m, hm0, hm, hmStationary, hmDeriv, ε, hε, hMin⟩ :=
    radial_stationary_branch hRoot hz hBalance
  have hmT : Tendsto m (𝓝 0) (𝓝 z) := by
    rw [← hm0]
    exact hm.continuousAt.tendsto
  let δ (t : ℝ) := t + ((IAnti t-I t)/t^4*t^2+t^3)/P
  let valid (t : ℝ) (x : ℝ × ℝ) := x ∈ depthTriangle 1 ∧ H t x < IAnti t+t^5
  let e (t : ℝ) (x : ℝ × ℝ) := t + (H t x-I t)/(t^2*P)
  have hδ : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa [δ] using hT.add ((hSmall.add (hT.pow 3)).div_const P)
  have heBound (t : ℝ) (ht : 0 < t) (x : ℝ × ℝ) (hx : valid t x) : e t x ≤ δ t := by
    have hEq : ((IAnti t-I t)/t^4*t^2+t^3)/P = (IAnti t+t^5-I t)/(t^2*P) := by
      field_simp [ht.ne',hP.ne']
      ring
    dsimp [e,δ]
    rw [hEq]
    exact add_le_add (le_refl t)
      (div_le_div_of_nonneg_right (sub_le_sub_right hx.2.le _) (mul_nonneg (pow_nonneg ht.le 2) hP.le))
  have heLoc (t : ℝ) (ht : 0 < t) (x : ℝ × ℝ) (hx : valid t x) (he : e t x < eta) :
      |(x.2 - x.1) / 2 / (t*z) - 1| + |(x.1 + x.2)/2 - (1-t*z)| / (t*z) ≤ C * Real.sqrt (e t x) :=
    hLocal t ht (x,gapDirection) ⟨hx.1,gap_direction_unit⟩ he
  have hUnif := uniform_normalized_depths hz hC hEta hδ valid e heBound heLoc
  obtain ⟨θ,hθ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (actual_boundary_comparison hRoot hz)
  have hΘ : ∀ᶠ t in 𝓝[>] 0, |t| < θ := by
    simpa [Real.norm_eq_abs] using ((continuous_norm.continuousAt.tendsto.comp hT).eventually
      (Iio_mem_nhds (by simpa using hθ)))
  have hM : Tendsto m (𝓝[>] 0) (𝓝 z) := hmT.mono_left nhdsWithin_le_nhds
  have hSmallTrial := (hT.mul hM).eventually (Iio_mem_nhds (show 0*z < 1/2 by norm_num))
  refine ⟨z,hz,hzMin,m,hm0,hm,hmStationary,hmDeriv,?_⟩
  filter_upwards [hPos,hUnif (min θ ε) (lt_min hθ hε),hΘ,
    hMin.filter_mono nhdsWithin_le_nhds,hM.eventually (Ioi_mem_nhds hz),hSmallTrial]
    with t ht hUnifT htθ hMinT hmPos htSmall
  let trial := depths (t,m t,m t)
  change trial ∈ depthTriangle 1 ∧ H t trial = IAnti t ∧
    ∀ x ∈ depthTriangle 1, x ≠ trial → H t trial < H t x
  have htM := mul_pos ht (show 0 < m t from hmPos)
  have hFeasM : trial ∈ depthTriangle 1 := by
    refine ⟨?_,?_,?_⟩ <;> dsimp [trial,depths] at * <;> linarith only [htM,htSmall]
  refine ⟨hFeasM, exact_minimum_of_strict_sublevel_comparison hFeasM (hAntiBdd t ht) (pow_pos ht 5) ?_⟩
  intro x hx hxNear hxNe
  let r := (x.2-x.1)/2/t
  let q := (1-(x.1+x.2)/2)/t
  have hxDepth : depths (t,r,q) = x := by
    apply Prod.ext <;> dsimp [depths,q,r] <;> field_simp [ht.ne'] <;> ring
  have ⟨hr,hq⟩ := hUnifT x ⟨hx,hxNear⟩
  have hInBall : (t,r,q) ∈ Metric.ball ((0,z,z) : ℝ × ℝ × ℝ) θ := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨htθ,hr.trans_le (min_le_left _ _),hq.trans_le (min_le_left _ _)⟩
  have ⟨hFeasEdge,hCompare⟩ := hBall (t,r,q) hInBall ht (hxDepth.symm ▸ hx)
  have hRI : r ∈ Ioo (z-ε) (z+ε) := by
    have hh := abs_lt.mp (hr.trans_le (min_le_right _ _))
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hqr : r ≤ q := by
    have hX := hx.2.2
    rw [← hxDepth] at hX
    change 1-t*q+t*r ≤ 1 at hX
    exact le_of_mul_le_mul_left (by linarith only [hX] : t*r ≤ t*q) ht
  have hEdge (hn : r ≠ m t) : H t trial < H t (depths (t,r,r)) := by
    have h := hMinT r hRI hn
    unfold boundaryProfile at h
    rw [normalized_matches_hessian hRoot ht hFeasM,
      normalized_matches_hessian hRoot ht hFeasEdge] at h
    have hh := (div_lt_div_iff_of_pos_right (pow_pos ht 2)).mp h
    dsimp [H] at *
    linarith only [hh]
  rcases lt_or_eq_of_le hqr with hqr | hqr
  · have hBelow : H t (depths (t,r,r)) < H t x := by simpa [H,hxDepth] using hCompare hqr
    by_cases hn : r = m t
    · simpa [trial,hn] using hBelow
    · exact (hEdge hn).trans hBelow
  · have hX : x = depths (t,r,r) := by simpa [← hqr] using hxDepth.symm
    have hn : r ≠ m t := by
      intro h
      apply hxNe
      simpa [trial,h] using hX
    rw [hX]
    exact hEdge hn

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
