/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Absolute fourth-order corrections at the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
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

private noncomputable def gapDerivative (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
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


private noncomputable def timeDerivative (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderiv ℝ f p (1, 0)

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
noncomputable def boundaryProfile (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  normalizedHessian c (p.1, p.2, p.2)

private theorem boundary_smooth {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    ContDiffAt ℝ 3 (boundaryProfile c) (0, z) := by
  have h := normalized_smooth hc hz
  let path (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2, p.2)
  have hPath : ContDiffAt ℝ 3 path (0, z) := by dsimp [path]; fun_prop
  exact h.comp (0, z) hPath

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

open AllPathWeakGap ProfileHalfGap FiniteScaleWeakGapLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
  (directional_approximation near_minimizer_ratios)

theorem radial_stationary_branch :
    let readS (input : ℝ × (ℝ × ℝ)) := boundaryProfile input.1 input.2
    ∀ {rho z : ℝ}, anchorRadialNumerator rho = 0 → 0 < z →
    2*(anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)*z^5 = 3*leadingGap rho 1 →
    let S (p : ℝ × ℝ) := readS (rho,p)
    ∃ m : ℝ → ℝ,
      m 0 = z ∧ ContDiffAt ℝ 2 m 0 ∧
      (∀ᶠ t in 𝓝 0, gapDerivative S (t, m t) = 0) ∧
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      HasDerivAt m (-M / (2*(anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)
        +12*leadingGap rho 1/z^5)) 0 ∧
      ∃ ε > 0, ∀ᶠ t in 𝓝 0, ∀ r ∈ Ioo (z-ε) (z+ε), r ≠ m t → S (t, m t) < S (t,r) := by
  intro readS rho z hRoot hz hBalance S
  obtain ⟨hrho, hD⟩ := radial_threshold_data hRoot
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let b := leadingGap rho 1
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
  exact ⟨m, hm0, hm, hmStat, hmDeriv, ε, hε, hMin⟩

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
