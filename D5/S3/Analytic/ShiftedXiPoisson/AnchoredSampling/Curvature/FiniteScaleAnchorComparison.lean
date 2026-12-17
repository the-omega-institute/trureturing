/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleAnchorComparison
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleAnchorComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite-scale comparison of the anchor Hessian with directional coercivity. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

/-! Finite-scale anchor estimates with a positive penalty for the mean component of the direction. -/

set_option autoImplicit false

private theorem rayleigh_with_retained_gap {a b p q k : ℝ} (h : q < p)
    (hUnit : a ^ 2 + b ^ 2 = 1) :
    q + (p-q)/2 * a^2 - 2*k^2/(p-q) ≤ p*a^2+2*k*a*b+q*b^2 := by
  have hGap : 0 < p-q := sub_pos.mpr h
  have hMul : (q + (p-q)/2*a^2 - (p*a^2+2*k*a*b+q*b^2))*(p-q) ≤ 2*k^2 := by
    nlinarith only [sq_nonneg ((p-q)*a+2*k*b), sq_nonneg (k*a),
      congrArg (fun v => (q*(p-q)-2*k^2)*v) hUnit]
  linarith only [(le_div_iff₀ hGap).2 hMul]

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private anchor_radial_root anchorRadialNumerator_strictAnti from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (gapCoefficient gap_coefficient_at_zero)
open private mixedCoefficient diagonals_at_zero_gap mixed_coefficient_at_root from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (meanDiagonal gapDiagonal D)

private theorem gap_coefficients_lipschitz {rho : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) :
    let p₀ : ℝ × ℝ × ℝ := (rho,1,0)
    let margin (p : ℝ × ℝ × ℝ) :=
      meanDiagonal p.1 p.2.1 p.2.2-gapDiagonal p.1 p.2.1 p.2.2
    let V (p : ℝ × ℝ × ℝ) := gapCoefficient p.1 p.2.1 p.2.2
    let L (p : ℝ × ℝ × ℝ) := V p - 2*(mixedCoefficient p.1 p.2.1 p.2.2)^2/margin p
    let A := (30*rho^2-33*rho+36)/(1-rho)
    ∃ C ≥ 0, ∃ eta > 0, ∀ p, dist p p₀ < eta →
      margin p₀/2 ≤ margin p ∧ |V p - A| ≤ C*dist p p₀ ∧ |L p - A| ≤ C*dist p p₀ := by
  intro p₀ margin V L A
  have hX : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hc : rho * 1 < 1 := by simpa using hr.2
  have hMargin : 0 < margin p₀ := sub_pos.mpr (diagonals_at_zero_gap zero_lt_one hc)
  have hMArg : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => meanDiagonal p.1 p.2.1 p.2.2) p₀ := by
    unfold meanDiagonal D meanEntry p₀
    fun_prop (disch := first | positivity | simp [hX])
  have hGArg : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => gapDiagonal p.1 p.2.1 p.2.2) p₀ := by
    unfold gapDiagonal D gapEntry p₀
    fun_prop (disch := first | positivity | simp [hX])
  have hMarginSmooth : ContDiffAt ℝ 1 margin p₀ := hMArg.sub hGArg
  have hV : ContDiffAt ℝ 1 V p₀ := by
    unfold V gapCoefficient p₀
    fun_prop (disch := first | positivity | simp [hX])
  have hMixed : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => mixedCoefficient p.1 p.2.1 p.2.2) p₀ := by
    unfold mixedCoefficient anchorRadialNumerator p₀
    fun_prop (disch := first | positivity | simp [hX])
  have hL : ContDiffAt ℝ 1 L p₀ :=
    hV.sub ((contDiffAt_const.mul (hMixed.pow 2)).div hMarginSmooth hMargin.ne')
  have hPair : ContDiffAt ℝ 1 (fun p => (V p,L p)) p₀ := hV.prodMk hL
  have hV₀ : V p₀ = A := by simpa [p₀,V,A] using gap_coefficient_at_zero zero_lt_one hc
  have hL₀ : L p₀ = A := by
    have hZero := mixed_coefficient_at_root (c := rho) (m := 1) (by simpa using hRoot)
    dsimp only [L, p₀, Prod.fst, Prod.snd]
    rw [hZero]
    simpa using hV₀
  obtain ⟨K,U,hU,hLip⟩ := hPair.exists_lipschitzOnWith
  have hMarginEvent : ∀ᶠ p in 𝓝 p₀, margin p₀/2 < margin p := by
    exact hMarginSmooth.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨eta,hEta,hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (show {p | margin p₀/2 < margin p} ∈ 𝓝 p₀ from hMarginEvent))
  refine ⟨K,K.coe_nonneg,eta,hEta,?_⟩
  intro p hp
  obtain ⟨hpU,hpM⟩ := hBall (Metric.mem_ball.mpr hp)
  have hDist := hLip.dist_le_mul p hpU p₀ (mem_of_mem_nhds hU)
  rw [Prod.dist_eq] at hDist
  change max (dist (V p) (V p₀)) (dist (L p) (L p₀)) ≤ _ at hDist
  rw [Real.dist_eq, Real.dist_eq, hV₀,hL₀] at hDist
  exact ⟨le_of_lt hpM,(max_le_iff.mp hDist).1,(max_le_iff.mp hDist).2⟩


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open PureAnchorCurvatureLimit WeightedCappedLimit
open private mixedEntry normalized_anchor_hessian_formula hessianQuadraticNumerator from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (antiDirection anchor_trial_exact)
open private mixed_decomposition gap_decomposition antiDirection_unit from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

private theorem anchor_with_mean_penalty {c m g : ℝ} {d : ℝ × ℝ} (hm : 0 < m)
    (hcm : c*m < 1) (hmg : |g| < m) (hGap : gapDiagonal c m g < meanDiagonal c m g)
    (hd : euclideanSquare d = 1) :
    let gap := meanDiagonal c m g-gapDiagonal c m g
    diagonalCurvature c m + g^2 * (gapCoefficient c m g-2*(mixedCoefficient c m g)^2/gap) +
        gap/4*(d.1+d.2)^2 ≤
      lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  intro gap
  let a := (d.1+d.2)/2
  let b := (d.2-d.1)/2
  let k := Real.sqrt 2
  have hk : k^2=2 := Real.sq_sqrt (by norm_num)
  have hu : (k*a)^2+(k*b)^2=1 := by
    rw [mul_pow,mul_pow,hk]
    unfold euclideanSquare at hd
    dsimp [a,b]
    nlinarith only [hd]
  have hdRep : (a-b,a+b)=d := by
    apply Prod.ext <;> dsimp [a,b] <;> ring
  have hSquare : (g/m)^2 < 1 := by
    rw [← sq_abs (g/m), ← one_pow (n := 2)]
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr
    rwa [abs_div,abs_of_pos hm,div_lt_one hm]
  have hEq := normalized_anchor_hessian_formula c m g a b hm hmg hcm
  rw [hdRep] at hEq
  let A := meanDiagonal c m g
  let B := g*mixedCoefficient c m g
  let W := gapDiagonal c m g
  have hRep : A*(k*a)^2+2*B*(k*a)*(k*b)+W*(k*b)^2 =
      lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
    rw [hEq,hessianQuadraticNumerator,mul_pow,mul_pow,hk]
    have hkTerm : 2*B*(k*a)*(k*b)=4*B*a*b := by
      linear_combination 2*B*a*b*hk
    rw [hkTerm]
    dsimp [A,B,W,meanDiagonal,gapDiagonal]
    rw [← mixed_decomposition hm hcm hSquare]
    have hDen : D c m g ≠ 0 := by unfold D; positivity
    rw [← show D c m g = m^5*(1-c*m)^3*(1-(g/m)^2)^4 by rfl]
    generalize D c m g = denom at hDen ⊢
    field_simp [hDen]
    ring
  rw [← hRep]
  convert rayleigh_with_retained_gap (k := B) (a := k*a) (b := k*b) hGap hu using 1
  dsimp [A,B,W,gap]
  rw [gap_decomposition hm hcm hSquare, mul_pow, hk]
  dsimp [a]
  ring


/-- The anchor contribution controls the directional mean and has a two-sided half-gap coefficient. -/
theorem finite_scale_anchor_comparison :
    let readAnchor (sample : ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
      let (c,m,g,d) := sample
      lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    ∃ C ≥ 0, ∃ kappa > 0, ∃ eta > 0,
      ∀ {c m g : ℝ}, c ∈ Ioo 0 1 → 0 ≤ g → g < m → m+g ≤ 1 →
        |c-rho|+1-m < eta →
        (∀ d : ℝ × ℝ, euclideanSquare d = 1 →
          diagonalCurvature c m + (A-C*(|c-rho|+1-m))*g^2 + kappa*(d.1+d.2)^2 ≤
            readAnchor (c,m,g,d)) ∧
        readAnchor (c,m,g,(Real.sqrt 2/2,-(Real.sqrt 2/2))) ≤
          diagonalCurvature c m + (A+C*(|c-rho|+1-m))*g^2 := by
  intro readAnchor rho hRoot A
  obtain ⟨reference,⟨hInterval,hReference⟩,_⟩ := anchor_radial_root
  have hEq : rho = reference := anchorRadialNumerator_strictAnti.injective (hRoot.trans hReference.symm)
  have hr : rho ∈ Ioo 0 1 := hEq ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨C,hC,eta,hEta,hBound⟩ := gap_coefficients_lipschitz hr hRoot
  let p₀ : ℝ × ℝ × ℝ := (rho,1,0)
  let margin (p : ℝ × ℝ × ℝ) :=
    meanDiagonal p.1 p.2.1 p.2.2-gapDiagonal p.1 p.2.1 p.2.2
  have hPositive : 0 < margin p₀ := by
    apply sub_pos.mpr
    exact diagonals_at_zero_gap (c := rho) (m := 1) zero_lt_one (by simpa using hr.2)
  refine ⟨C,hC,margin p₀/8,by positivity,eta,hEta,?_⟩
  intro c m g hc hg hgm hCap hClose
  let p : ℝ × ℝ × ℝ := (c,m,g)
  let E := |c-rho|+1-m
  have hm1 : m ≤ 1 := by linarith
  have hm : 0 < m := hg.trans_lt hgm
  have hcm : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm1).trans_lt hc.2
  have hmg : |g| < m := by rwa [abs_of_nonneg hg]
  have hDist : dist p p₀ ≤ E := by
    change dist (c,m,g) (rho,1,0) ≤ _
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero,abs_of_nonneg hg,
      abs_of_nonpos (sub_nonpos.mpr hm1)]
    exact max_le (by dsimp [E]; linarith) (max_le
      (by dsimp [E]; linarith [abs_nonneg (c-rho)])
      (by dsimp [E]; linarith [abs_nonneg (c-rho)]))
  obtain ⟨hMargin,hV,hL⟩ := hBound p (hDist.trans_lt hClose)
  change margin p₀/2 ≤ margin p at hMargin
  have hMarginP : 0 < margin p := (half_pos hPositive).trans_le hMargin
  have hv := (abs_le.mp (hV.trans (mul_le_mul_of_nonneg_left hDist hC))).2
  have hl := (abs_le.mp (hL.trans (mul_le_mul_of_nonneg_left hDist hC))).1
  change gapCoefficient c m g - A ≤ C*E at hv
  change -(C*E) ≤ gapCoefficient c m g - 2*(mixedCoefficient c m g)^2/margin p - A at hl
  constructor
  · intro d hd
    have hActual := anchor_with_mean_penalty hm hcm hmg (sub_pos.mp hMarginP) hd
    have hG := mul_le_mul_of_nonneg_right
      (show A-C*E ≤ gapCoefficient c m g-2*(mixedCoefficient c m g)^2/margin p by linarith)
      (sq_nonneg g)
    have hM := mul_le_mul_of_nonneg_right
      (show margin p₀/8 ≤ margin p/4 by linarith) (sq_nonneg (d.1+d.2))
    change diagonalCurvature c m + g^2 *
      (gapCoefficient c m g - 2*(mixedCoefficient c m g)^2/margin p) +
      margin p/4*(d.1+d.2)^2 ≤ _ at hActual
    rw [mul_comm (g^2)] at hActual
    linarith only [hActual,hG,hM]
  · change lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) antiDirection ≤ _
    rw [anchor_trial_exact hm hcm hmg]
    have hG := mul_le_mul_of_nonneg_right (show gapCoefficient c m g ≤ A+C*E by linarith) (sq_nonneg g)
    rw [mul_comm (g^2)]
    exact add_le_add_right hG _

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison
