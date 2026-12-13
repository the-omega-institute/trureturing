/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Smooth boundary optimization for the radial weak-gap Hessian. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Normalize the restricted Hessian and obtain a strict stationary minimum on the depth boundary. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit

noncomputable def depths (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (1-p.1*p.2.2-p.1*p.2.1, 1-p.1*p.2.2+p.1*p.2.1)

noncomputable def normalizedHessian (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let m := 1-p.1*p.2.2
  let g := p.1*p.2.1
  p.2.1^2*CubicDepthInfima.gapSquareCoefficient c (m, g^2) + p.2.2^2*radialCoefficient c c m +
    regularizedHessian (outerResidue c) (depths p) gapDirection / p.2.1^3

private theorem normalized_zero_time {c : ℝ} (hc : c ∈ Ioo 0 1) (r q : ℝ) :
    normalizedHessian c (0, r, q) =
      r^2*anchorScaleCoefficient c 1 + q^2*radialCoefficient c c 1 + leadingGap c 1/r^3 := by
  have hHalf : halfGap gapDirection ^ 2 = 1/2 := by
    unfold halfGap gapDirection
    rw [show (Real.sqrt 2 / 2 - -(Real.sqrt 2/2))/2 = Real.sqrt 2/2 by ring]
    exact half_sqrt_two_sq
  have hLeading := (residues_at_collision (c := c) zero_lt_one (by simpa using hc.2)).2
  unfold normalizedHessian
  simp only [zero_mul, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [← show (0 : ℝ)^2 = 0 by norm_num]
  rw [CubicDepthInfima.gap_square_coefficient_eq,
    gap_coefficient_at_zero zero_lt_one (by simpa using hc.2)]
  have hReg : regularizedHessian (outerResidue c) (depths (0, r, q)) gapDirection = leadingGap c 1 := by
    unfold regularizedHessian
    have hEq : depths (0, r, q) = (1, 1) := by simp [depths]
    rw [hEq, hHalf]
    have hGap : halfGap ((1, 1) : ℝ × ℝ) = 0 := by norm_num [halfGap]
    rw [hGap]
    ring_nf at hLeading ⊢
    exact hLeading
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), hReg, anchorScaleCoefficient]

private theorem normalized_smooth {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    ContDiffAt ℝ 3 (normalizedHessian c) (0, z, z) := by
  let a : ℝ × ℝ := (1, 1)
  let d := gapDirection
  have hR : ContDiffAt ℝ 5 (outerResidue c) a := by
    have h₂ : 0 < 2-c := by linarith [hc.2]
    have h₃ : 0 < 2-c-c := by linarith [hc.2]
    unfold outerResidue
    fun_prop (disch := norm_num [a, h₂.ne', h₃.ne'])
  have h1 : ContDiffAt ℝ 3 (fun x => fderiv ℝ (outerResidue c) x d) a :=
    (hR.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 3 (fun x => iteratedFDeriv ℝ 2 (outerResidue c) x (fun _ => d)) a := by
    have hh := hR.iteratedFDeriv_right (i := 2) (m := 3) (by norm_num)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ (fun _ : Fin 2 => d)).contDiff.contDiffAt.comp a hh
  have h0 : ContDiffAt ℝ 3 (regularizedHessian (outerResidue c) · d) a := by
    unfold regularizedHessian halfGap
    have hBase : ContDiffAt ℝ 3 (outerResidue c) a := hR.of_le (by norm_num)
    fun_prop
  have hDepth : ContDiffAt ℝ 3 (fun p => regularizedHessian (outerResidue c) (depths p) d)
      ((0, z, z) : ℝ × ℝ × ℝ) := by
    have hX : ContDiffAt ℝ 3 depths ((0, z, z) : ℝ × ℝ × ℝ) := by unfold depths; fun_prop
    have hEq : depths (0, z, z) = a := by simp [depths, a]
    have hAt : ContDiffAt ℝ 3 (regularizedHessian (outerResidue c) · d) (depths (0, z, z)) := hEq.symm ▸ h0
    exact hAt.comp (0, z, z) hX
  have hA : ContDiffAt ℝ 3 (CubicDepthInfima.gapSquareCoefficient c) (1, 0) := by
    unfold CubicDepthInfima.gapSquareCoefficient
    fun_prop (disch := norm_num [(sub_pos.mpr hc.2).ne'])
  have hD : ContDiffAt ℝ 3 (radialCoefficient c c) 1 := by
    unfold radialCoefficient U
    fun_prop (disch := simp [sub_ne_zero.mpr (ne_of_gt hc.2), hc.1.ne'])
  let m (p : ℝ × ℝ × ℝ) := 1-p.1*p.2.2
  let g (p : ℝ × ℝ × ℝ) := p.1*p.2.1
  have hm : ContDiffAt ℝ 3 m (0, z, z) := by unfold m; fun_prop
  have hmg : ContDiffAt ℝ 3 (fun p => (m p, (g p)^2)) (0, z, z) := by unfold m g; fun_prop
  have hAtA : ContDiffAt ℝ 3 (CubicDepthInfima.gapSquareCoefficient c) ((fun p => (m p, (g p)^2)) (0, z, z)) := by
    simpa [m, g] using hA
  have hAtD : ContDiffAt ℝ 3 (radialCoefficient c c) (m (0, z, z)) := by simpa [m] using hD
  have ha := hAtA.comp (0, z, z) hmg
  have hd := hAtD.comp (0, z, z) hm
  change ContDiffAt ℝ 3 (fun p => CubicDepthInfima.gapSquareCoefficient c (m p, (g p)^2)) (0, z, z) at ha
  change ContDiffAt ℝ 3 (fun p => radialCoefficient c c (m p)) (0, z, z) at hd
  change ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ => p.2.1^2*CubicDepthInfima.gapSquareCoefficient c (m p, (g p)^2) +
    p.2.2^2 * radialCoefficient c c (m p) + regularizedHessian (outerResidue c) (depths p) d / p.2.1^3)
    (0, z, z)
  fun_prop (disch := simp [hz.ne'])

private theorem normalized_deficit_derivative {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    fderiv ℝ (normalizedHessian c) (0, z, z) (0, 0, 1) = 2*z*radialCoefficient c c 1 := by
  have hD : HasFDerivAt (normalizedHessian c) (fderiv ℝ (normalizedHessian c) (0, z, z))
      (0, z, z) := ((normalized_smooth hc hz).differentiableAt (by norm_num)).hasFDerivAt
  have hLine : HasDerivAt (fun q : ℝ => ((0 : ℝ), z, q)) (0, 0, 1) z :=
    (hasDerivAt_const z 0).prodMk ((hasDerivAt_const z z).prodMk (hasDerivAt_id z))
  have h := (hD.comp_hasDerivAt_of_eq z hLine rfl).deriv
  change deriv (fun q => normalizedHessian c (0, z, q)) z = _ at h
  rw [show (fun q => normalizedHessian c (0, z, q)) =
    (fun q => z^2*anchorScaleCoefficient c 1 + q^2*radialCoefficient c c 1 + leadingGap c 1/z^3)
    from funext (normalized_zero_time hc z)] at h
  rw [← h]
  have hVal := (((hasDerivAt_pow 2 z).mul_const (radialCoefficient c c 1)).const_add
    (z^2*anchorScaleCoefficient c 1)).add_const (leadingGap c 1/z^3)
  have hv : HasDerivAt
      (fun q => z^2*anchorScaleCoefficient c 1 + q^2*radialCoefficient c c 1 + leadingGap c 1/z^3)
      (2*z*radialCoefficient c c 1) z := by
    convert hVal using 1
    norm_num
  exact hv.deriv

private theorem radial_threshold_data {c : ℝ} (hRoot : anchorRadialNumerator c = 0) :
    c ∈ Ioo 0 1 ∧ 0 < radialCoefficient c c 1 := by
  obtain ⟨_, hInterval, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hc : c ∈ Ioo 0 1 := hUnique c hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1, hInterval.2.trans (by norm_num)⟩
  obtain ⟨hPos, hLimit⟩ := critical_radial_quadratic_coefficient (m := 1) hc.1 zero_lt_one
    (by simpa using hc.2) (by simpa using hRoot)
  have hCont : ContinuousAt (radialCoefficient c c) 1 := by
    have hDen : 0 < 1-c := sub_pos.mpr hc.2
    unfold radialCoefficient U
    fun_prop (disch := simp [hDen.ne', hc.1.ne'])
  have hEq := tendsto_nhds_unique hCont.tendsto (by simpa only [mul_one, one_pow] using hLimit)
  exact ⟨hc, hEq.symm ▸ (by simpa only [mul_one, one_pow] using hPos)⟩

theorem normalized_matches_hessian :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c,w,x,d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {c t r q : ℝ}, anchorRadialNumerator c = 0 → 0 < t →
    depths (t, r, q) ∈ depthTriangle 1 →
    normalizedHessian c (t, r, q) =
      (readH (c, t^5, depths (t, r, q), gapDirection) - diagonalCurvature c 1) / t^2 := by
  intro readH c t r q hRoot ht hx
  have hc := (radial_threshold_data hRoot).1
  dsimp only [readH]
  let x := depths (t, r, q)
  let m := 1-t*q
  let g := t*r
  have hxy : x = (m-g, m+g) := rfl
  have hLower : 0 < m-g := hx.1
  have hLt : m-g < m+g := hx.2.1
  have hUpper : m+g ≤ 1 := hx.2.2
  have hm : 0 < m := by linarith
  have hg : 0 < g := by linarith
  have hm_le : m ≤ 1 := by linarith
  have hcm := (mul_le_of_le_one_right hc.1.le hm_le).trans_lt hc.2
  have hgm : |g| < m := by rwa [abs_of_pos hg, ← sub_pos]
  have hAnchor := anchor_trial_exact (c := c) hm hcm hgm
  have hFlip := recovery_basis_quadratic (w := 0) ⟨hc.1.le, hc.2.le⟩ hx 0 (-1)
  have hVec : (0 : ℝ) • meanDirection + (-1 : ℝ) • gapDirection = antiDirection := by
    apply Prod.ext <;> simp [gapDirection, antiDirection]
  rw [hVec] at hFlip
  norm_num at hFlip
  rw [← hxy, hFlip] at hAnchor
  have hRad := critical_radial_decomposition hc.1 zero_lt_one hm
    (by simpa using hc.2) hcm (by simpa using hRoot)
  rw [mul_one] at hRad
  have hRadEq : diagonalCurvature c m =
      diagonalCurvature c 1 + (m-1)^2 * radialCoefficient c c m := by linarith only [hRad]
  have hTotal := hessian_add_weights (α := 1) (β := 0) (γ := t^5)
    ⟨hc.1, hc.2.le⟩ (p := (x, gapDirection)) ⟨hx, gap_direction_unit⟩
  simp only [zero_mul, add_zero] at hTotal
  have hGap : halfGap x = g := by rw [hxy]; unfold halfGap; ring
  have hReg := gap_hessian_has_regularization (gap_domain_open c) (residues_smooth c).2
    (capped_mem_gap_domain hc hx.1 hx.2.1.le hx.2.2)
    (show halfGap x ≠ 0 by rw [hGap]; exact hg.ne') (d := gapDirection)
  rw [← show normalizeCost 0 0 1 c =
    (fun p => outerResidue c p/(p.2-p.1)) from funext (outer_split c), hGap] at hReg
  change r^2*CubicDepthInfima.gapSquareCoefficient c (m, g^2)+q^2*radialCoefficient c c m+
    regularizedHessian (outerResidue c) x gapDirection/r^3 = _
  change _ = (lineHessian (normalizeCost 1 0 (t^5) c) x gapDirection-diagonalCurvature c 1)/t^2
  rw [CubicDepthInfima.gap_square_coefficient_eq, hTotal, hAnchor, hRadEq, ← hReg]
  have hr : 0 < r := pos_of_mul_pos_right hg ht.le
  dsimp only [m, g]
  field_simp [ht.ne', hr.ne']
  ring


private theorem local_boundary_strict_monotonicity {F : ℝ × ℝ × ℝ → ℝ} {z : ℝ}
    (hDiff : ∀ᶠ x in 𝓝 ((0, z, z) : ℝ × ℝ × ℝ), DifferentiableAt ℝ F x)
    (hSlope : ContinuousAt (fun x => fderiv ℝ F x (0, 0, 1)) (0, z, z))
    (hPos : 0 < fderiv ℝ F (0, z, z) (0, 0, 1)) :
    ∀ᶠ x in 𝓝 ((0, z, z) : ℝ × ℝ × ℝ),
      x.2.1 < x.2.2 → F (x.1, x.2.1, x.2.1) < F x := by
  have hAll := hDiff.and (hSlope.eventually (Ioi_mem_nhds hPos))
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  filter_upwards [Metric.ball_mem_nhds ((0, z, z) : ℝ × ℝ × ℝ) hε] with x hx hxOrd
  rcases x with ⟨t, r, q⟩
  change r < q at hxOrd
  have hSlice (v : ℝ) (hv : v ∈ Icc r q) :
      DifferentiableAt ℝ F (t, r, v) ∧ 0 < fderiv ℝ F (t, r, v) (0, 0, 1) := by
    have hBounds : |t| < ε ∧ |r-z| < ε ∧ |q-z| < ε := by
      simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using hx
    apply hBall
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hBounds.1, hBounds.2.1, abs_lt.mpr
      ⟨(abs_lt.mp hBounds.2.1).1.trans_le (sub_le_sub_right hv.1 _),
        (sub_le_sub_right hv.2 _).trans_lt (abs_lt.mp hBounds.2.2).2⟩⟩
  let f (v : ℝ) := F (t, r, v)
  have hf (v : ℝ) (hv : v ∈ Icc r q) :
      HasDerivAt f (fderiv ℝ F (t, r, v) (0, 0, 1)) v := by
    have hLine : HasDerivAt (fun s : ℝ => (t, r, s)) (0, 0, 1) v :=
      (hasDerivAt_const v t).prodMk ((hasDerivAt_const v r).prodMk (hasDerivAt_id v))
    exact (hSlice v hv).1.hasFDerivAt.comp_hasDerivAt_of_eq v hLine rfl
  have hMono : StrictMonoOn f (Icc r q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r q)
    · exact fun v hv => (hf v hv).continuousAt.continuousWithinAt
    · intro v hv
      have hv' := interior_subset hv
      rw [(hf v hv').deriv]
      exact (hSlice v hv').2
  exact hMono ⟨le_rfl, hxOrd.le⟩ ⟨hxOrd.le, le_rfl⟩ hxOrd

theorem actual_boundary_comparison :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c,w,x,d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {c z : ℝ}, anchorRadialNumerator c = 0 → 0 < z →
    ∀ᶠ p in 𝓝 ((0, z, z) : ℝ × ℝ × ℝ),
      0 < p.1 → depths p ∈ depthTriangle 1 →
      let b := (p.1, p.2.1, p.2.1)
      depths b ∈ depthTriangle 1 ∧ (p.2.1 < p.2.2 →
        readH (c,p.1^5,depths b,gapDirection) <
        readH (c,p.1^5,depths p,gapDirection)) := by
  intro readH c z hRoot hz
  dsimp only [readH]
  obtain ⟨hc, hRadial⟩ := radial_threshold_data hRoot
  let N := normalizedHessian c
  let center : ℝ × ℝ × ℝ := (0, z, z)
  have hSmooth := normalized_smooth hc hz
  have hDiff : ∀ᶠ p in 𝓝 center, DifferentiableAt ℝ N p :=
    (hSmooth.eventually (by norm_num)).mono fun _ hp => hp.differentiableAt (by norm_num)
  have hDeriv : ContinuousAt (fun p => fderiv ℝ N p (0, 0, 1)) center :=
    (hSmooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hPos : 0 < fderiv ℝ N center (0, 0, 1) := by
    change 0 < fderiv ℝ (normalizedHessian c) (0, z, z) (0, 0, 1)
    rw [normalized_deficit_derivative hc hz]
    positivity
  filter_upwards [local_boundary_strict_monotonicity hDiff hDeriv hPos] with p hMono ht hx
  rcases p with ⟨t, r, q⟩
  have hLt : 1-t*q-t*r < 1-t*q+t*r := hx.2.1
  have hUpper : 1-t*q+t*r ≤ 1 := hx.2.2
  have hLower : 0 < 1-t*q-t*r := hx.1
  have hr : 0 < r := pos_of_mul_pos_right (by linarith only [hLt]) ht.le
  have hqr : r ≤ q := le_of_mul_le_mul_left (by linarith only [hUpper] : t*r ≤ t*q) ht
  have hProd := mul_le_mul_of_nonneg_left hqr ht.le
  have hTR := mul_pos ht hr
  have hBoundary : depths (t, r, r) ∈ depthTriangle 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change 0 < 1-t*r-t*r
      linarith only [hLower, hProd]
    · change 1-t*r-t*r < 1-t*r+t*r
      linarith only [hTR]
    · change 1-t*r+t*r ≤ 1
      linarith
  refine ⟨hBoundary, ?_⟩
  intro hlt
  have h := hMono hlt
  change normalizedHessian c (t, r, r) < normalizedHessian c (t, r, q) at h
  rw [normalized_matches_hessian hRoot ht hBoundary, normalized_matches_hessian hRoot ht hx] at h
  have hh := (div_lt_div_iff_of_pos_right (pow_pos ht 2)).mp h
  linarith only [hh]

noncomputable def gapDerivative (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderiv ℝ f p (0, 1)

private theorem scalar_stationary_path {f : ℝ × ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 3 f (0, z))
    (hZero : gapDerivative f (0, z) = 0)
    (hNonzero : gapDerivative (gapDerivative f) (0, z) ≠ 0) :
    ∃ y : ℝ → ℝ, y 0 = z ∧ ContDiffAt ℝ 2 y 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), gapDerivative f (t, y t) = 0) ∧
      HasDerivAt y (-fderiv ℝ (gapDerivative f) (0, z) (1, 0) /
        gapDerivative (gapDerivative f) (0, z)) 0 := by
  let D := gapDerivative f
  let v := fderiv ℝ D (0, z)
  let a : ℝ := v (0, 1)
  have ha : a ≠ 0 := hNonzero
  have hSmooth : ContDiffAt ℝ 2 D (0, z) := by
    unfold D gapDerivative
    exact (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)
  have he : v.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) = (e : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext_ring
    change v (0, 1) = e 1
    simp [e, ContinuousLinearEquiv.unitsEquivAut_apply, a]
  have hInv : (fderiv ℝ D (0, z) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    change (v.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible
    rw [he]
    exact ContinuousLinearMap.isInvertible_equiv
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let y := hSmooth.implicitFunction hn hInv
  refine ⟨y, hSmooth.implicitFunction_apply_self hn hInv, hSmooth.contDiffAt_implicitFunction hn hInv, ?_, ?_⟩
  · have hz : D (0, z) = 0 := hZero
    simpa only [hz] using hSmooth.eventually_apply_implicitFunction hn hInv
  · have hs := (hSmooth.hasStrictFDerivAt_implicitFunction hn hInv).hasFDerivAt.hasDerivAt
    change HasDerivAt y ((-(v.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
      v.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) 0 at hs
    rw [he, ContinuousLinearMap.inverse_equiv] at hs
    simpa [ContinuousLinearEquiv.unitsEquivAut_apply_symm, e, a, v, gapDerivative, div_eq_mul_inv, neg_mul] using hs

private theorem positive_second_derivative_minimum {f : ℝ × ℝ → ℝ} {z : ℝ} {y : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f (0, z)) (hy : Tendsto y (𝓝 0) (𝓝 z))
    (hStationary : ∀ᶠ t in 𝓝 0, gapDerivative f (t, y t) = 0)
    (hPos : 0 < gapDerivative (gapDerivative f) (0, z)) :
    ∃ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Ioo (z-ε) (z+ε), r ≠ y t → f (t, y t) < f (t, r) := by
  let D := gapDerivative f
  have hD : ContDiffAt ℝ 2 D (0, z) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hCont : ContinuousAt (gapDerivative D) (0, z) :=
    (hD.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hGrad : ∀ᶠ p in 𝓝 ((0, z) : ℝ × ℝ), 0 < gapDerivative D p :=
    hCont.eventually (Ioi_mem_nhds hPos)
  have hNear := ((hf.eventually (by norm_num)).and (hD.eventually (by norm_num))).and hGrad
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨ε, hε, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε, hy.eventually (Metric.ball_mem_nhds z hε), hStationary]
    with t ht hyt hY
  have hAt (r : ℝ) (hr : r ∈ Ioo (z-ε) (z+ε)) :
      (ContDiffAt ℝ 3 f (t, r) ∧ ContDiffAt ℝ 2 D (t, r)) ∧ 0 < gapDerivative D (t, r) := by
    apply hBall
    have hr' : |r-z| < ε := abs_lt.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] using ⟨ht, hr'⟩
  have hYmem : y t ∈ Ioo (z-ε) (z+ε) := by
    have h' : |y t-z| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using hyt
    exact ⟨by linarith only [(abs_lt.mp h').1], by linarith only [(abs_lt.mp h').2]⟩
  have hF' (r : ℝ) (hr : r ∈ Ioo (z-ε) (z+ε)) :
      HasDerivAt (fun u => f (t, u)) (D (t, r)) r := by
    have hLine : HasDerivAt (fun u : ℝ => (t, u)) (0, 1) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    exact ((hAt r hr).1.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq r hLine rfl
  have hD' (r : ℝ) (hr : r ∈ Ioo (z-ε) (z+ε)) :
      HasDerivAt (fun u => D (t, u)) (gapDerivative D (t, r)) r := by
    have hLine : HasDerivAt (fun u : ℝ => (t, u)) (0, 1) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    exact ((hAt r hr).1.2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq r hLine rfl
  have hMono : StrictMonoOn (fun u => D (t, u)) (Ioo (z-ε) (z+ε)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun r hr => (hD' r hr).continuousAt.continuousWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hD' r hr').deriv]
      exact (hAt r hr').2
  intro r hr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hInterval : Icc r (y t) ⊆ Ioo (z-ε) (z+ε) :=
      fun _ hv => ⟨hr.1.trans_le hv.1, hv.2.trans_lt hYmem.2⟩
    have hAnti : StrictAntiOn (fun u => f (t, u)) (Icc r (y t)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact fun v hv => (hF' v (hInterval hv)).continuousAt.continuousWithinAt
      · intro v hv
        have hv' := interior_subset hv
        rw [interior_Icc] at hv
        have hvlt := hv.2
        rw [(hF' v (hInterval hv')).deriv, ← hY]
        exact hMono (hInterval hv') hYmem hvlt
    exact hAnti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hInterval : Icc (y t) r ⊆ Ioo (z-ε) (z+ε) :=
      fun _ hv => ⟨hYmem.1.trans_le hv.1, hv.2.trans_lt hr.2⟩
    have hIncreasing : StrictMonoOn (fun u => f (t, u)) (Icc (y t) r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun v hv => (hF' v (hInterval hv)).continuousAt.continuousWithinAt
      · intro v hv
        have hv' := interior_subset hv
        rw [interior_Icc] at hv
        have hvgt := hv.1
        rw [(hF' v (hInterval hv')).deriv, ← hY]
        exact hMono hYmem (hInterval hv') hvgt
    exact hIncreasing ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt


noncomputable def timeDerivative (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderiv ℝ f p (1, 0)

noncomputable def boundaryProfile (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  normalizedHessian c (p.1, p.2, p.2)

private theorem boundary_smooth {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    ContDiffAt ℝ 3 (boundaryProfile c) (0, z) := by
  have h := normalized_smooth hc hz
  let path (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2, p.2)
  have hPath : ContDiffAt ℝ 3 path (0, z) := by dsimp [path]; fun_prop
  exact h.comp (0, z) hPath

private theorem boundary_slice_derivative {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    let A := anchorScaleCoefficient c 1 + radialCoefficient c c 1
    let b := leadingGap c 1
    gapDerivative (boundaryProfile c) (0, z) = 2*A*z - 3*b/z^4 ∧
      gapDerivative (gapDerivative (boundaryProfile c)) (0, z) = 2*A + 12*b/z^5 := by
  intro A b
  let F := boundaryProfile c
  have hSmooth := boundary_smooth hc hz
  have hD : ContDiffAt ℝ 2 (gapDerivative F) (0, z) :=
    (hSmooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hF : (fun r : ℝ => F (0, r)) = fun r => A*r^2+b/r^3 := by
    funext r
    change normalizedHessian c (0, r, r) = _
    rw [normalized_zero_time hc]
    dsimp [A, b]
    ring
  have hDeriv (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun r : ℝ => F (0, r)) (2*A*r-3*b/r^4) r := by
    rw [hF]
    have hh := ((hasDerivAt_pow 2 r).const_mul A).add
      ((hasDerivAt_const r b).div (hasDerivAt_pow 3 r) (pow_ne_zero _ hr.ne'))
    convert hh using 1
    norm_num
    field_simp [hr.ne']
    ring
  have hFirst (r : ℝ) (hr : 0 < r) : gapDerivative F (0, r) = 2*A*r-3*b/r^4 := by
    have hLine : HasDerivAt (fun u : ℝ => ((0:ℝ), u)) (0, 1) r :=
      (hasDerivAt_const r 0).prodMk (hasDerivAt_id r)
    have h := (((boundary_smooth hc hr).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq r hLine rfl).deriv
    exact h.symm.trans (hDeriv r hr).deriv
  refine ⟨hFirst z hz, ?_⟩
  have hLine : HasDerivAt (fun u : ℝ => ((0:ℝ), u)) (0, 1) z :=
    (hasDerivAt_const z 0).prodMk (hasDerivAt_id z)
  have h := ((hD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq z hLine rfl)
  have hSecond : HasDerivAt (fun r : ℝ => 2*A*r-3*b/r^4) (2*A+12*b/z^5) z := by
    have hh := ((hasDerivAt_id z).const_mul (2*A)).sub
      ((hasDerivAt_const z (3*b)).div (hasDerivAt_pow 4 z) (pow_ne_zero _ hz.ne'))
    have hFun : HasDerivAt (fun r : ℝ => 2*A*r-3*b/r^4) _ z := hh
    convert hFun using 1
    norm_num
    field_simp [hz.ne']
    ring
  have hPositive : ∀ᶠ r in 𝓝 z, 0 < r := Ioi_mem_nhds hz
  have hEq : (fun r : ℝ => gapDerivative F (0, r)) =ᶠ[𝓝 z] fun r => 2*A*r-3*b/r^4 :=
    hPositive.mono fun r hr => hFirst r hr
  have hh := h.congr_of_eventuallyEq hEq.symm
  exact hh.deriv.symm.trans hSecond.deriv

private theorem boundary_time_profile {c r : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator c = 0) (hr : 0 < r) :
    timeDerivative (boundaryProfile c) (0, r) =
      -r^3*(deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1) -
        deriv (leadingGap c) 1/r^2 := by
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hFeas : ∀ᶠ t in 𝓝[>] 0, depths (t, r, r) ∈ depthTriangle 1 := by
    have hSmall := (hT.mul_const r).eventually (Iio_mem_nhds (show 0*r < 1/2 by norm_num))
    filter_upwards [hPos, hSmall] with t ht htSmall
    have htr := mul_pos ht hr
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [depths] at * <;> linarith only [htr, htSmall]
  have hLimit := CubicDepthInfima.cubic_along_depth_path hRoot hr
    (r := fun _ => r) (q := fun _ => r) tendsto_const_nhds tendsto_const_nhds hFeas
  have hLine : HasDerivAt (fun t : ℝ => (t, r)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
  have hDeriv : HasDerivAt (fun t : ℝ => boundaryProfile c (t, r))
      (timeDerivative (boundaryProfile c) (0, r)) 0 :=
    ((boundary_smooth hc hr).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hLine rfl
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp
    hDeriv.hasDerivWithinAt
  apply tendsto_nhds_unique hSlope
  apply hLimit.congr'
  filter_upwards [hPos, hFeas] with t ht hx
  simp only [slope_fun_def_field, sub_zero]
  change _ = (normalizedHessian c (t, r, r)-normalizedHessian c (0, r, r))/t
  rw [normalized_matches_hessian hRoot ht hx, normalized_zero_time hc]
  unfold depths
  field_simp [ht.ne', hr.ne']

private theorem boundary_mixed_derivative {c z : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator c = 0) (hz : 0 < z) :
    fderiv ℝ (gapDerivative (boundaryProfile c)) (0, z) (1, 0) =
      -3*z^2*(deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1) +
        2*deriv (leadingGap c) 1/z^3 := by
  let S := boundaryProfile c
  let A := deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1
  let B := deriv (leadingGap c) 1
  have hSmooth := boundary_smooth hc hz
  have hDiff := (hSmooth.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hMixed :
      fderiv ℝ (gapDerivative S) (0, z) (1, 0) = fderiv ℝ (timeDerivative S) (0, z) (0, 1) := by
    unfold gapDerivative timeDerivative
    rw [fderiv_clm_apply hDiff (differentiableAt_const _),
      fderiv_clm_apply hDiff (differentiableAt_const _)]
    simpa using hSmooth.isSymmSndFDerivAt (by norm_num [minSmoothness]) (1, 0) (0, 1)
  have hLine : HasDerivAt (fun r : ℝ => ((0 : ℝ), r)) (0, 1) z :=
    (hasDerivAt_const z 0).prodMk (hasDerivAt_id z)
  have hT : DifferentiableAt ℝ (timeDerivative S) (0, z) := hDiff.clm_apply (differentiableAt_const _)
  have hDeriv := hT.hasFDerivAt.comp_hasDerivAt_of_eq z hLine rfl
  have hEq : (fun r => timeDerivative S (0, r)) =ᶠ[𝓝 z] fun r => -r^3*A-B/r^2 := by
    filter_upwards [show ∀ᶠ r : ℝ in 𝓝 z, 0 < r from Ioi_mem_nhds hz] with r hr
    exact boundary_time_profile hc hRoot hr
  have hExplicit : HasDerivAt (fun r : ℝ => -r^3*A - B/r^2) (-3*z^2*A+2*B/z^3) z := by
    have hh := ((hasDerivAt_pow 3 z).neg.mul_const A).sub
      ((hasDerivAt_const z B).div (hasDerivAt_pow 2 z) (pow_ne_zero _ hz.ne'))
    have hFun : HasDerivAt (fun r : ℝ => -r^3*A-B/r^2) _ z := hh
    convert hFun using 1
    norm_num
    field_simp [hz.ne']
    ring
  rw [hMixed]
  exact (hDeriv.congr_of_eventuallyEq hEq.symm).deriv.symm.trans hExplicit.deriv

theorem radial_stationary_branch :
    let readS (input : ℝ × (ℝ × ℝ)) := boundaryProfile input.1 input.2
    ∀ {rho z : ℝ}, anchorRadialNumerator rho = 0 → 0 < z →
    2*(anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)*z^5 = 3*leadingGap rho 1 →
    let S (p : ℝ × ℝ) := readS (rho,p)
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
      + 2*deriv (leadingGap rho) 1/z^3
    ContDiffAt ℝ 3 S (0, z) ∧
    S (0,z) = (A+D)*z^2+b/z^3 ∧
    gapDerivative (gapDerivative S) (0,z) = 2*(A+D)+12*b/z^5 ∧
    (∀ r > 0, timeDerivative S (0,r) =
      -r^3*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1) -
        deriv (leadingGap rho) 1/r^2) ∧
    fderiv ℝ (gapDerivative S) (0,z) (1,0) = M ∧
    ∃ m : ℝ → ℝ,
      m 0 = z ∧ ContDiffAt ℝ 2 m 0 ∧
      (∀ᶠ t in 𝓝 0, gapDerivative S (t, m t) = 0) ∧
      HasDerivAt m (-M / (2*(A+D)+12*b/z^5)) 0 ∧
      ∃ ε > 0, ∀ᶠ t in 𝓝 0, ∀ r ∈ Ioo (z-ε) (z+ε), r ≠ m t → S (t, m t) < S (t,r) := by
  intro readS rho z hRoot hz hBalance S A D b M
  obtain ⟨hrho, hD⟩ := radial_threshold_data hRoot
  have hApos : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
  have hbpos : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  have hD₀ : 0 < D := hD
  have hDerivs := boundary_slice_derivative hrho hz
  have hSecond : gapDerivative (gapDerivative S) (0, z) = 2*(A+D)+12*b/z^5 := hDerivs.2
  have hSecondPos : 0 < gapDerivative (gapDerivative S) (0, z) := by
    rw [hSecond]
    positivity
  have hFirst : gapDerivative S (0, z) = 0 := by
    rw [hDerivs.1]
    change 2*(A+D)*z-3*b/z^4 = 0
    apply (sub_eq_zero.mpr ?_)
    apply (eq_div_iff (pow_ne_zero 4 hz.ne')).2
    linear_combination hBalance
  have hSmooth := boundary_smooth hrho hz
  obtain ⟨m, hm0, hm, hmStat, hmDeriv⟩ := scalar_stationary_path hSmooth hFirst hSecondPos.ne'
  have hmT : Tendsto m (𝓝 0) (𝓝 z) := by
    rw [← hm0]
    exact hm.continuousAt.tendsto
  obtain ⟨ε, hε, hMin⟩ := positive_second_derivative_minimum hSmooth hmT hmStat hSecondPos
  have hMixed := boundary_mixed_derivative hrho hRoot hz
  rw [hMixed, hSecond] at hmDeriv
  have hBase : S (0,z) = (A+D)*z^2+b/z^3 := by
    change normalizedHessian rho (0,z,z) = _
    rw [normalized_zero_time hrho]
    dsimp [A,D,b]
    ring
  exact ⟨hSmooth, hBase, hSecond, fun r hr => boundary_time_profile hrho hRoot hr, hMixed,
    m, hm0, hm, hmStat, hmDeriv, ε, hε, hMin⟩


end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
