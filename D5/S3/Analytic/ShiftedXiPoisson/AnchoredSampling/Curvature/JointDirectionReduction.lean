/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact and smooth reduction of the weak-gap Hessian over the unit circle. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization

/-! Directional minimization in the scaled weak-gap coordinates. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain (coordinateMixed)

noncomputable section

def outerScaledMixed (rho : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (regularizedHessian (outerResidue rho) (depths p) (0, 1) -
    regularizedHessian (outerResidue rho) (depths p) (1, 0)) / (2 * p.2.1 ^ 3)

private theorem outerScaledMixed_zero (rho r q : ℝ) :
    outerScaledMixed rho (0, r, q) = 0 := by
  unfold outerScaledMixed regularizedHessian depths halfGap
  norm_num

private theorem outerScaledMixed_smooth {rho r q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (outerScaledMixed rho) (0, r, q) := by
  let a : ℝ × ℝ := (1, 1)
  have hR : ContDiffAt ℝ 5 (outerResidue rho) a := by
    have h₂ : 0 < 2 - rho := by linarith [hrho.2]
    have h₃ : 0 < 2 - rho - rho := by linarith [hrho.2]
    unfold outerResidue
    fun_prop (disch := norm_num [a, h₂.ne', h₃.ne'])
  have hRegularized (d : ℝ × ℝ) :
      ContDiffAt ℝ 3 (fun p => regularizedHessian (outerResidue rho) (depths p) d) (0, r, q) := by
    have h1 : ContDiffAt ℝ 3 (fun x => fderiv ℝ (outerResidue rho) x d) a :=
      (hR.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ 3
        (fun x => iteratedFDeriv ℝ 2 (outerResidue rho) x (fun _ => d)) a := by
      have hh := hR.iteratedFDeriv_right (i := 2) (m := 3) (by norm_num)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ
        (fun _ : Fin 2 => d)).contDiff.contDiffAt.comp a hh
    have h0 : ContDiffAt ℝ 3 (regularizedHessian (outerResidue rho) · d) a := by
      unfold regularizedHessian halfGap
      have hBase : ContDiffAt ℝ 3 (outerResidue rho) a := hR.of_le (by norm_num)
      fun_prop
    have hDepth : ContDiffAt ℝ 3 depths ((0, r, q) : ℝ × ℝ × ℝ) := by unfold depths; fun_prop
    have hx : depths (0, r, q) = a := by simp [depths, a]
    exact (hx.symm ▸ h0 : ContDiffAt ℝ 3 (regularizedHessian (outerResidue rho) · d)
      (depths (0, r, q))).comp (0, r, q) hDepth
  unfold outerScaledMixed
  apply ((hRegularized (0, 1)).sub (hRegularized (1, 0))).div (by fun_prop)
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hr)

private theorem outerScaledMixed_exact {rho t r q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (ht : 0 < t) (hr : 0 < r)
    (hx : depths (t, r, q) ∈ depthTriangle 1) :
    t ^ 3 * coordinateMixed (normalizeCost 0 0 1 rho) (depths (t, r, q)) =
      outerScaledMixed rho (t, r, q) := by
  let x := depths (t, r, q)
  have hGap : halfGap x = t * r := by dsimp [x, depths, halfGap]; ring
  have hReg (d : ℝ × ℝ) :
      (t * r) ^ 3 * lineHessian (normalizeCost 0 0 1 rho) x d =
        regularizedHessian (outerResidue rho) x d := by
    have h := gap_hessian_has_regularization (gap_domain_open rho) (residues_smooth rho).2
      (capped_mem_gap_domain hrho hx.1 hx.2.1.le hx.2.2)
      (show halfGap x ≠ 0 by rw [hGap]; exact (mul_pos ht hr).ne') (d := d)
    rwa [← show normalizeCost 0 0 1 rho =
      (fun p => outerResidue rho p / (p.2 - p.1)) from funext (outer_split rho), hGap] at h
  unfold coordinateMixed outerScaledMixed
  rw [← hReg (0, 1), ← hReg (1, 0)]
  field_simp [hr.ne']
  ring

open FiniteScaleGapComparison FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain (coordinateMixed)
open private anchor_mixed radial_numerator_slope from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private mixedCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

private def anchorScaledMixed (rho : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let deficit := p.1 * p.2.2
  let m := 1 - deficit
  let x := rho * m
  let j := p.1 * p.2.1 / m
  let slope := rho * (-76 + 106 * rho - 72 * rho ^ 2)
  let a := slope - (53 - 72 * rho) * rho ^ 2 * deficit - 24 * rho ^ 3 * deficit ^ 2
  let k := 24 * x ^ 3 - 42 * x ^ 2 + 20 * x - 8
  p.2.1 * (p.2.2 * a + p.1 * p.2.1 ^ 2 * k / m ^ 2 - p.1 ^ 3 * p.2.1 ^ 4 * x ^ 2 / m ^ 4) /
    (2 * m ^ 6 * (1 - x) ^ 2 * (1 - j ^ 2) ^ 4)

private theorem anchorScaledMixed_smooth {rho r q : ℝ} (hrho : rho ≠ 1) :
    ContDiffAt ℝ 3 (anchorScaledMixed rho) (0, r, q) := by
  unfold anchorScaledMixed
  fun_prop (disch := norm_num [sub_ne_zero.mpr (Ne.symm hrho)])

private theorem anchorScaledMixed_zero (rho r q : ℝ) :
    anchorScaledMixed rho (0, r, q) =
      r * q * (rho * (-76 + 106 * rho - 72 * rho ^ 2)) / (2 * (1 - rho) ^ 2) := by
  unfold anchorScaledMixed
  simp
  ring

private theorem anchorScaledMixed_exact {rho t r q : ℝ}
    (hroot : anchorRadialNumerator rho = 0) (ht : 0 < t) (hq : 0 < q)
    (hm : 0 < 1 - t * q) (hg : |t * r| < 1 - t * q) (hCap : rho * (1 - t * q) < 1) :
    coordinateMixed (normalizeCost 1 0 0 rho)
        (1 - t * q - t * r, 1 - t * q + t * r) =
      t ^ 2 * anchorScaledMixed rho (t, r, q) := by
  let m := 1 - t * q
  let g := t * r
  let x := rho * m
  let j := g / m
  have hDef : t * q ≠ 0 := (mul_pos ht hq).ne'
  have hSlope := (div_eq_iff hDef).mp (radial_numerator_slope hroot hDef)
  have hJ : j ^ 2 < 1 := by
    have hAbs : |j| < 1 := by
      unfold j g m
      rwa [abs_div, abs_of_pos hm, div_lt_one hm]
    simpa only [sq_abs, one_pow] using
      (sq_lt_sq₀ (abs_nonneg j) (zero_le_one : (0 : ℝ) ≤ 1)).2 hAbs
  have hJNe := (sub_pos.mpr hJ).ne'
  have hmNe : m ≠ 0 := hm.ne'
  have hX := (sub_pos.mpr hCap).ne'
  rw [anchor_mixed hm hg hCap]
  unfold mixedCoefficient anchorScaledMixed
  dsimp only
  rw [hSlope]
  field_simp [hm.ne', hX, hJNe]

open FixedCapWeakGap WeightedCappedLimit SignedDirectionGain
open private positive_collision_separation from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private normalized_anchor_hessian_formula hessianQuadraticNumerator mixedEntry from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (D meanDiagonal gapDiagonal)

def anchorSeparation (rho : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  meanDiagonal rho (1 - p.1 * p.2.2) (p.1 * p.2.1) -
    gapDiagonal rho (1 - p.1 * p.2.2) (p.1 * p.2.1)

private theorem anchorSeparation_exact {rho m g : ℝ}
    (hm : 0 < m) (hg : |g| < m) (hc : rho * m < 1) :
    lineHessian (normalizeCost 1 0 0 rho) (m - g, m + g) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (m - g, m + g) gapDirection =
      meanDiagonal rho m g - gapDiagonal rho m g := by
  let s := Real.sqrt 2 / 2
  have hs : s ^ 2 = 1 / 2 := half_sqrt_two_sq
  have hMean := normalized_anchor_hessian_formula rho m g s 0 hm hg hc
  have hAnti := normalized_anchor_hessian_formula rho m g 0 s hm hg hc
  have hd₁ : (s - 0, s + 0) = meanDirection := by simp [s, meanDirection]
  have hd₂ : (0 - s, 0 + s) = gapDirection := by simp [s, gapDirection]
  rw [hd₁] at hMean
  rw [hd₂] at hAnti
  rw [hMean, hAnti]
  unfold hessianQuadraticNumerator meanDiagonal gapDiagonal D
  simp only [hs, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero, add_zero, zero_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem anchorSeparation_smooth {rho r q : ℝ} (hrho : rho ≠ 1) :
    ContDiffAt ℝ 3 (anchorSeparation rho) (0, r, q) := by
  unfold anchorSeparation meanDiagonal gapDiagonal D meanEntry gapEntry
  fun_prop (disch := norm_num [sub_ne_zero.mpr (Ne.symm hrho)])

private theorem anchorSeparation_zero_eq {rho r q : ℝ} (hrho : rho < 1) :
    anchorSeparation rho (0, r, q) =
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection := by
  simpa [anchorSeparation] using
    (anchorSeparation_exact (rho := rho) (m := 1) (g := 0) zero_lt_one (by simp)
      (by simpa using hrho)).symm

private theorem anchorSeparation_zero_pos {rho r q : ℝ} (hrho : rho < 1) :
    0 < anchorSeparation rho (0, r, q) := by
  rw [anchorSeparation_zero_eq hrho]
  exact positive_collision_separation hrho

def jointScaledMixed (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  anchorScaledMixed c p + outerScaledMixed c p

private theorem jointScaledMixed_exact {c t r q : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator c = 0) (ht : 0 < t) (hr : 0 < r)
    (hFeas : depths (t, r, q) ∈ depthTriangle 1) :
    coordinateMixed (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q)) =
      t ^ 2 * jointScaledMixed c (t, r, q) := by
  let x := depths (t, r, q)
  let m := 1 - t * q
  let g := t * r
  have hLower : 0 < m - g := hFeas.1
  have hUpper : m + g ≤ 1 := hFeas.2.2
  have hg : 0 < g := mul_pos ht hr
  have hm : 0 < m := by linarith
  have hMQ : m ≤ 1 := by linarith
  have hCap : c * m < 1 := (mul_le_of_le_one_right hc.1.le hMQ).trans_lt hc.2
  have hAbs : |g| < m := by rwa [abs_of_pos hg, ← sub_pos]
  have hq : 0 < q := by
    have hTQ : 0 < t * q := by
      change 1 - t * q + t * r ≤ 1 at hUpper
      linarith only [hUpper, mul_pos ht hr]
    exact pos_of_mul_pos_right hTQ ht.le
  have hAnchor := anchorScaledMixed_exact hRoot ht hq hm hAbs hCap
  have hOuter := outerScaledMixed_exact hc ht hr hFeas
  have ha := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, (0, 1))) ⟨hFeas, by norm_num [euclideanSquare]⟩
  have hb := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, (1, 0))) ⟨hFeas, by norm_num [euclideanSquare]⟩
  simp only [zero_mul, add_zero] at ha hb
  have hMix : coordinateMixed (normalizeCost 1 0 (t ^ 5) c) x =
      coordinateMixed (normalizeCost 1 0 0 c) x +
        t ^ 5 * coordinateMixed (normalizeCost 0 0 1 c) x := by
    unfold coordinateMixed
    rw [ha, hb]
    ring
  rw [hMix]
  change coordinateMixed (normalizeCost 1 0 0 c) (1 - t * q - t * r, 1 - t * q + t * r) +
    t ^ 5 * coordinateMixed (normalizeCost 0 0 1 c) (depths (t, r, q)) = _
  rw [hAnchor]
  rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring, mul_assoc, hOuter, jointScaledMixed, mul_add]

private theorem jointScaledMixed_smooth_zero {c r q : ℝ} (hc : c ∈ Ioo 0 1) (hr : 0 < r) :
    ContDiffAt ℝ 3 (jointScaledMixed c) (0, r, q) ∧
      jointScaledMixed c (0, r, q) =
        r * q * (c * (-76 + 106 * c - 72 * c ^ 2)) / (2 * (1 - c) ^ 2) := by
  refine ⟨(anchorScaledMixed_smooth hc.2.ne).add (outerScaledMixed_smooth hc hr.ne'), ?_⟩
  rw [jointScaledMixed, outerScaledMixed_zero, add_zero, anchorScaledMixed_zero]

def outerScaledDiagonal (c : ℝ) (d : ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  regularizedHessian (outerResidue c) (depths p) d / p.2.1 ^ 3

private theorem outerScaledDiagonal_exact {c t r q : ℝ} (d : ℝ × ℝ)
    (hc : c ∈ Ioo 0 1) (ht : 0 < t) (hr : 0 < r)
    (hx : depths (t, r, q) ∈ depthTriangle 1) :
    t ^ 5 * lineHessian (normalizeCost 0 0 1 c) (depths (t, r, q)) d =
      t ^ 2 * outerScaledDiagonal c d (t, r, q) := by
  let x := depths (t, r, q)
  have hGap : halfGap x = t * r := by dsimp [x, depths, halfGap]; ring
  have h := gap_hessian_has_regularization (gap_domain_open c) (residues_smooth c).2
    (capped_mem_gap_domain hc hx.1 hx.2.1.le hx.2.2)
    (show halfGap x ≠ 0 by rw [hGap]; exact (mul_pos ht hr).ne') (d := d)
  rw [← show normalizeCost 0 0 1 c =
      (fun p => outerResidue c p / (p.2 - p.1)) from funext (outer_split c), hGap] at h
  change t ^ 5 * lineHessian (normalizeCost 0 0 1 c) x d =
    t ^ 2 * (regularizedHessian (outerResidue c) x d / r ^ 3)
  rw [← h]
  field_simp [hr.ne']
  ring

private theorem outerScaledDiagonal_smooth {c r q : ℝ} (d : ℝ × ℝ)
    (hc : c ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (outerScaledDiagonal c d) (0, r, q) := by
  let a : ℝ × ℝ := (1, 1)
  have hR : ContDiffAt ℝ 5 (outerResidue c) a := by
    have h₂ : 0 < 2 - c := by linarith [hc.2]
    have h₃ : 0 < 2 - c - c := by linarith [hc.2]
    unfold outerResidue
    fun_prop (disch := norm_num [a, h₂.ne', h₃.ne'])
  have h1 : ContDiffAt ℝ 3 (fun x => fderiv ℝ (outerResidue c) x d) a :=
    (hR.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 3
      (fun x => iteratedFDeriv ℝ 2 (outerResidue c) x (fun _ => d)) a := by
    have hh := hR.iteratedFDeriv_right (i := 2) (m := 3) (by norm_num)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ
      (fun _ => d)).contDiff.contDiffAt.comp a hh
  have h0 : ContDiffAt ℝ 3 (regularizedHessian (outerResidue c) · d) a := by
    unfold regularizedHessian halfGap
    have hBase : ContDiffAt ℝ 3 (outerResidue c) a := hR.of_le (by norm_num)
    fun_prop
  have hDepth : ContDiffAt ℝ 3 depths ((0, r, q) : ℝ × ℝ × ℝ) := by unfold depths; fun_prop
  have hx : depths (0, r, q) = a := by simp [depths, a]
  have hReg : ContDiffAt ℝ 3 (fun p => regularizedHessian (outerResidue c) (depths p) d)
      (0, r, q) :=
    (hx.symm ▸ h0 : ContDiffAt ℝ 3 (regularizedHessian (outerResidue c) · d)
      (depths (0, r, q))).comp (0, r, q) hDepth
  unfold outerScaledDiagonal
  exact hReg.div (by fun_prop) (pow_ne_zero _ hr)

def jointSeparation (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  anchorSeparation c p + p.1 ^ 2 * (outerScaledDiagonal c meanDirection p -
    outerScaledDiagonal c gapDirection p)

private theorem jointSeparation_smooth_pos {c r q : ℝ} (hc : c ∈ Ioo 0 1) (hr : 0 < r) :
    ContDiffAt ℝ 3 (jointSeparation c) (0, r, q) ∧ 0 < jointSeparation c (0, r, q) := by
  have hA := anchorSeparation_smooth (r := r) (q := q) hc.2.ne
  have hM := outerScaledDiagonal_smooth (q := q) meanDirection hc hr.ne'
  have hG := outerScaledDiagonal_smooth (q := q) gapDirection hc hr.ne'
  constructor
  · unfold jointSeparation
    fun_prop
  · simpa [jointSeparation] using (anchorSeparation_zero_pos (r := r) (q := q) hc.2)

open private mean_direction_unit from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

private theorem jointSeparation_exact {c t r q : ℝ} (hc : c ∈ Ioo 0 1) (ht : 0 < t)
    (hr : 0 < r) (hx : depths (t, r, q) ∈ depthTriangle 1) :
    let H := lineHessian (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q))
    H meanDirection - H gapDirection = jointSeparation c (t, r, q) := by
  intro H
  let x := depths (t, r, q)
  let m := 1 - t * q
  let g := t * r
  have hLower : 0 < m - g := hx.1
  have hUpper : m + g ≤ 1 := hx.2.2
  have hg : 0 < g := mul_pos ht hr
  have hm : 0 < m := by linarith
  have hMQ : m ≤ 1 := by linarith
  have hCap : c * m < 1 := (mul_le_of_le_one_right hc.1.le hMQ).trans_lt hc.2
  have hAbs : |g| < m := by rwa [abs_of_pos hg, ← sub_pos]
  have hAnchor := anchorSeparation_exact hm hAbs hCap
  have hM := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, meanDirection)) ⟨hx, mean_direction_unit⟩
  have hG := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, gapDirection)) ⟨hx, gap_direction_unit⟩
  simp only [zero_mul, add_zero] at hM hG
  rw [outerScaledDiagonal_exact meanDirection hc ht hr hx] at hM
  rw [outerScaledDiagonal_exact gapDirection hc ht hr hx] at hG
  change lineHessian (normalizeCost 1 0 (t ^ 5) c) x meanDirection -
    lineHessian (normalizeCost 1 0 (t ^ 5) c) x gapDirection = _
  rw [hM, hG]
  change _ = (meanDiagonal c m g - gapDiagonal c m g) +
    t ^ 2 * (outerScaledDiagonal c meanDirection (t, r, q) - outerScaledDiagonal c gapDirection (t, r, q))
  change lineHessian (normalizeCost 1 0 0 c) x meanDirection -
    lineHessian (normalizeCost 1 0 0 c) x gapDirection =
    meanDiagonal c m g - gapDiagonal c m g at hAnchor
  linarith only [hAnchor, mul_sub (t ^ 2) (outerScaledDiagonal c meanDirection (t, r, q))
    (outerScaledDiagonal c gapDirection (t, r, q))]

open WeightedCappedLimit SignedDirectionGain
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain (coordinateMixed)
open private exact_directional_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain (direction_norm)
open private direction_basis_image from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain

private theorem direction_eq_or_eq_neg_of_line {T B a b u v : ℝ} (hT : 0 < T)
    (hab : a ^ 2 + b ^ 2 = 1) (huv : u ^ 2 + v ^ 2 = 1)
    (hAbLine : T * a + B * b = 0) (hUvLine : T * u + B * v = 0) :
    (u = a ∧ v = b) ∨ (u = -a ∧ v = -b) := by
  have hScale (p q : ℝ) (hUnit : p ^ 2 + q ^ 2 = 1) (hLine : T * p + B * q = 0) :
      (T ^ 2 + B ^ 2) * q ^ 2 = T ^ 2 := by
    have hP : T * p = -B * q := by linarith only [hLine]
    calc
      (T ^ 2 + B ^ 2) * q ^ 2 = (-B * q) ^ 2 + (T * q) ^ 2 := by ring
      _ = (T * p) ^ 2 + (T * q) ^ 2 := by rw [hP]
      _ = T ^ 2 * (p ^ 2 + q ^ 2) := by ring
      _ = T ^ 2 := by rw [hUnit, mul_one]
  have hCoeff : 0 < T ^ 2 + B ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hT) (sq_nonneg B)
  have hSq := mul_left_cancel₀ hCoeff.ne' ((hScale u v huv hUvLine).trans (hScale a b hab hAbLine).symm)
  have hFactored : (v - b) * (v + b) = 0 := by nlinarith only [hSq]
  rcases mul_eq_zero.mp hFactored with hSub | hAdd
  · have hEq : v = b := sub_eq_zero.mp hSub
    rw [hEq] at hUvLine
    refine Or.inl ⟨mul_left_cancel₀ hT.ne' ?_, hEq⟩
    linarith only [hUvLine, hAbLine]
  · have hEq : v = -b := eq_neg_of_add_eq_zero_left hAdd
    rw [hEq] at hUvLine
    refine Or.inr ⟨mul_left_cancel₀ hT.ne' ?_, hEq⟩
    rw [mul_neg]
    linarith only [hUvLine, hAbLine]

private theorem equality_on_rayleigh_circle {A B Q E a b u v : ℝ}
    (hT : 0 < A - Q + E) (hRoot : E * (A - Q + E) = B ^ 2)
    (hab : a ^ 2 + b ^ 2 = 1) (huv : u ^ 2 + v ^ 2 = 1)
    (hBranch : (A - Q + E) * a + B * b = 0) :
    A * u ^ 2 + 2 * B * u * v + Q * v ^ 2 = Q - E ↔
      ((u = a ∧ v = b) ∨ (u = -a ∧ v = -b)) := by
  have hIdentity : ((A - Q + E) * u + B * v) ^ 2 =
      (A - Q + E) * (A * u ^ 2 + 2 * B * u * v + Q * v ^ 2 - (Q - E)) := by
    linear_combination -(Q - E) * (A - Q + E) * huv - v ^ 2 * hRoot
  constructor
  · intro hEq
    have hSquare : ((A - Q + E) * u + B * v) ^ 2 = 0 := by
      rw [hIdentity, hEq, sub_self, mul_zero]
    exact direction_eq_or_eq_neg_of_line hT hab huv hBranch (sq_eq_zero_iff.mp hSquare)
  · intro h
    have huvLine : (A - Q + E) * u + B * v = 0 := by
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rwa [hu, hv]
      · rw [hu, hv]
        linear_combination -hBranch
    rw [huvLine] at hIdentity
    have hProduct : (A - Q + E) * (A * u ^ 2 + 2 * B * u * v + Q * v ^ 2 - (Q - E)) = 0 := by
      simpa using hIdentity.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left hT.ne')

set_option maxHeartbeats 400000 in
-- The coordinate expansion and the equality case of the Rayleigh quotient need extra elaboration.
private theorem pointwise_direction_minimum {rho w : ℝ} {x : ℝ × ℝ}
    (hc : rho ∈ Icc 0 1) (hx : x ∈ depthTriangle 1)
    (hDiag : lineHessian (normalizeCost 1 0 w rho) x gapDirection <
      lineHessian (normalizeCost 1 0 w rho) x meanDirection) :
    let H := lineHessian (normalizeCost 1 0 w rho) x
    let B := coordinateMixed (normalizeCost 1 0 w rho) x
    let D := H meanDirection - H gapDirection
    let E := 2 * B ^ 2 / (Real.sqrt (D ^ 2 + 4 * B ^ 2) + D)
    let T := D + E
    let s := Real.sqrt (B ^ 2 + T ^ 2)
    let a := -B / s
    let b := T / s
    let dStar := a • meanDirection + b • gapDirection
    euclideanSquare dStar = 1 ∧ H dStar = H gapDirection - E ∧
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        H gapDirection - E ≤ H d ∧ (H d = H gapDirection - E ↔ d = dStar ∨ d = -dStar) := by
  intro H B D E T s a b dStar
  obtain ⟨hE0, _, hUnit, hValue, hMin⟩ := exact_directional_minimum (B := B) hDiag
  change a ^ 2 + b ^ 2 = 1 at hUnit
  have hBasis (u v : ℝ) : H (u • meanDirection + v • gapDirection) =
      H meanDirection * u ^ 2 + 2 * B * u * v + H gapDirection * v ^ 2 :=
    recovery_basis_quadratic (w := w) hc hx u v
  have hD : 0 < D := sub_pos.mpr hDiag
  have hT : 0 < T := add_pos_of_pos_of_nonneg hD hE0
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity : 0 < B ^ 2 + T ^ 2)
  have hLine : T * a + B * b = 0 := by
    dsimp only [a, b]
    field_simp [hs.ne']
    ring
  have hRoot : E * T = B ^ 2 := by
    let R := Real.sqrt (D ^ 2 + 4 * B ^ 2)
    have hR2 : R ^ 2 = D ^ 2 + 4 * B ^ 2 := Real.sq_sqrt (by positivity)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hRD : 0 < R + D := add_pos_of_nonneg_of_pos hR hD
    have hEq : E = (R - D) / 2 := by
      change 2 * B ^ 2 / (R + D) = (R - D) / 2
      apply (div_eq_iff hRD.ne').2
      nlinarith only [hR2]
    change E * (D + E) = B ^ 2
    rw [hEq]
    nlinarith only [hR2]
  have hStar : H dStar = H gapDirection - E := (hBasis a b).trans hValue
  refine ⟨(direction_norm a b).trans hUnit, hStar, ?_⟩
  intro d hd
  have hDimg : d ∈ {p : ℝ × ℝ | euclideanSquare p = 1} := hd
  rw [← direction_basis_image] at hDimg
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := hDimg
  have hUV : u ^ 2 + v ^ 2 = 1 := huv
  have hEq := equality_on_rayleigh_circle hT hRoot hUnit hUV hLine
  have hNeg : (-a) • meanDirection + (-b) • gapDirection = -dStar := by
    simp only [dStar, neg_smul, neg_add_rev]
    exact add_comm _ _
  refine ⟨(hMin u v hUV).trans_eq (hBasis u v).symm, ?_⟩
  constructor
  · intro h
    rw [hBasis] at h
    rcases hEq.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl (by rw [hu, hv])
    · exact Or.inr (by simpa [hu, hv] using hNeg)
  · intro h
    rcases h with h | h
    · exact h ▸ hStar
    · rw [h, ← hNeg, hBasis]
      have hNegUnit : (-a) ^ 2 + (-b) ^ 2 = 1 := by simpa only [neg_sq] using hUnit
      exact (equality_on_rayleigh_circle hT hRoot hUnit hNegUnit hLine).mpr
        (Or.inr ⟨rfl, rfl⟩)

def scaledGain (B D : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * B p ^ 2 / (Real.sqrt (D p ^ 2 + 4 * (p.1 ^ 2 * B p) ^ 2) + D p)

private theorem smooth_scaledGain {B D : ℝ × ℝ × ℝ → ℝ} {z : ℝ}
    (hB : ContDiffAt ℝ 3 B (0, z, z)) (hD : ContDiffAt ℝ 3 D (0, z, z))
    (hPos : 0 < D (0, z, z)) :
    ContDiffAt ℝ 3 (scaledGain B D) (0, z, z) ∧
    scaledGain B D (0, z, z) = B (0, z, z) ^ 2 / D (0, z, z) := by
  let radicand (p : ℝ × ℝ × ℝ) := D p ^ 2 + 4 * (p.1 ^ 2 * B p) ^ 2
  have hRad : ContDiffAt ℝ 3 radicand (0, z, z) := by unfold radicand; fun_prop
  have hRad0 : radicand (0, z, z) = D (0, z, z) ^ 2 := by simp [radicand]
  have hSqrt : ContDiffAt ℝ 3 (fun p => Real.sqrt (radicand p)) (0, z, z) :=
    hRad.sqrt (hRad0 ▸ (pow_pos hPos 2).ne')
  have hSqrt0 : Real.sqrt (radicand (0, z, z)) = D (0, z, z) := by
    rw [hRad0, Real.sqrt_sq hPos.le]
  have hDen : Real.sqrt (radicand (0, z, z)) + D (0, z, z) ≠ 0 := by
    rw [hSqrt0]
    exact (add_pos hPos hPos).ne'
  constructor
  · exact (show ContDiffAt ℝ 3 (fun p => 2 * B p ^ 2) (0, z, z) by fun_prop).div
      (hSqrt.add hD) hDen
  · change 2 * B (0, z, z) ^ 2 / (Real.sqrt (radicand (0, z, z)) + D (0, z, z)) = _
    rw [hSqrt0]
    rw [← two_mul, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

private theorem scaledGain_factor {B D : ℝ × ℝ × ℝ → ℝ} (p : ℝ × ℝ × ℝ) :
    2 * (p.1 ^ 2 * B p) ^ 2 /
      (Real.sqrt (D p ^ 2 + 4 * (p.1 ^ 2 * B p) ^ 2) + D p) =
    p.1 ^ 4 * scaledGain B D p := by
  rw [scaledGain, ← mul_div_assoc, mul_pow]
  ring

def reducedJointProfile (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  normalizedHessian c p - p.1 ^ 2 * scaledGain (jointScaledMixed c) (jointSeparation c) p

def jointDirectionCoeffs (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let B := p.1 ^ 2 * jointScaledMixed c p
  let T := jointSeparation c p + p.1 ^ 4 * scaledGain (jointScaledMixed c) (jointSeparation c) p
  let s := Real.sqrt (B ^ 2 + T ^ 2)
  (-B / s, T / s)

def jointDirection (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (jointDirectionCoeffs c p).1 • meanDirection + (jointDirectionCoeffs c p).2 • gapDirection

set_option maxHeartbeats 400000 in
-- The original Hessian and both normalization identities are expanded together in this comparison.
theorem reduced_joint_profile_exact :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {c t r q : ℝ}, c ∈ Ioo 0 1 → anchorRadialNumerator c = 0 → 0 < t → 0 < r →
    depths (t, r, q) ∈ depthTriangle 1 → 0 < jointSeparation c (t, r, q) →
    let H (d : ℝ × ℝ) := readH (c, t ^ 5, depths (t, r, q), d)
    let V := diagonalCurvature c 1 + t ^ 2 * reducedJointProfile c (t, r, q)
    let dStar := jointDirection c (t, r, q)
    euclideanSquare dStar = 1 ∧ H dStar = V ∧
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        V ≤ H d ∧ (H d = V ↔ d = dStar ∨ d = -dStar) := by
  intro readH c t r q hc hRoot ht hr hx hPos H V dStar
  let D := H meanDirection - H gapDirection
  let B := coordinateMixed (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q))
  let C := 2 * B ^ 2 / (Real.sqrt (D ^ 2 + 4 * B ^ 2) + D)
  let T := D + C
  let s := Real.sqrt (B ^ 2 + T ^ 2)
  let a := -B / s
  let b := T / s
  have hSep : D = jointSeparation c (t, r, q) := jointSeparation_exact hc ht hr hx
  have hB : B = t ^ 2 * jointScaledMixed c (t, r, q) := jointScaledMixed_exact hc hRoot ht hr hx
  have hGain : C = t ^ 4 * scaledGain (jointScaledMixed c) (jointSeparation c) (t, r, q) := by
    change 2 * B ^ 2 / (Real.sqrt (D ^ 2 + 4 * B ^ 2) + D) = _
    rw [hSep, hB]
    exact scaledGain_factor (t, r, q)
  have hStarEq : a • meanDirection + b • gapDirection = dStar := by
    unfold dStar jointDirection jointDirectionCoeffs
    change (-B / s) • meanDirection + (T / s) • gapDirection = _
    dsimp only [s, T]
    rw [hSep, hB, hGain]
  have hDiag : H gapDirection < H meanDirection := sub_pos.mp (by rwa [hSep] : 0 < D)
  obtain ⟨hUnit, hValue, hMin⟩ :=
    pointwise_direction_minimum (w := t ^ 5) ⟨hc.1.le, hc.2.le⟩ hx hDiag
  change euclideanSquare (a • meanDirection + b • gapDirection) = 1 at hUnit
  change H (a • meanDirection + b • gapDirection) = H gapDirection - C at hValue
  have hValueEq : H gapDirection - C = V := by
    have hn : normalizedHessian c (t, r, q) =
        (H gapDirection - diagonalCurvature c 1) / t ^ 2 := normalized_matches_hessian hRoot ht hx
    have hH := (eq_div_iff (pow_ne_zero 2 ht.ne')).mp hn
    rw [hGain]
    unfold V reducedJointProfile
    change H gapDirection - t ^ 4 * scaledGain (jointScaledMixed c) (jointSeparation c) (t, r, q) =
      diagonalCurvature c 1 + t ^ 2 * (normalizedHessian c (t, r, q) -
        t ^ 2 * scaledGain (jointScaledMixed c) (jointSeparation c) (t, r, q))
    linear_combination -hH
  rw [hStarEq] at hUnit hValue
  refine ⟨hUnit, hValue.trans hValueEq, ?_⟩
  intro d hd
  have hMinAt := hMin d hd
  change H gapDirection - C ≤ H d ∧ (H d = H gapDirection - C ↔
      d = a • meanDirection + b • gapDirection ∨ d = -(a • meanDirection + b • gapDirection)) at hMinAt
  rwa [hStarEq, hValueEq] at hMinAt

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
