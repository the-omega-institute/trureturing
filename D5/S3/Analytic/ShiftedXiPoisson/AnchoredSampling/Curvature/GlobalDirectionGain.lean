/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Fourth-order directional gain after optimizing the depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum


/-! The directional improvement between two actual depth infima. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap FiniteScaleGapComparison
open AllPathWeakGap ProfileHalfGap FiniteScaleWeightedComparison FiniteScaleWeakGapInfimum
open FiniteScaleWeakGapLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (recovery_basis_quadratic meanDirection gapDirection half_sqrt_two_sq gap_direction_unit)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain (coordinateMixed)
open private anchor_mixed radial_numerator_slope exact_directional_minimum mean_direction_unit positive_collision_separation from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private mixedCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

private theorem anchor_mixed_path {rho z : ℝ} {gapRatio deficitRatio : ℝ → ℝ}
    (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z)
    (hGap : Tendsto gapRatio (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto deficitRatio (𝓝[>] 0) (𝓝 z)) :
    let m t := 1 - t * deficitRatio t
    let g t := t * gapRatio t
    Tendsto (fun t => coordinateMixed (normalizeCost 1 0 0 rho) (m t - g t, m t + g t) / t ^ 2)
      (𝓝[>] 0) (𝓝 (rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2))) := by
  intro m g
  let slope := rho * (-76 + 106 * rho - 72 * rho ^ 2)
  let q (d : ℝ) := slope - (53 - 72 * rho) * rho ^ 2 * d - 24 * rho ^ 3 * d ^ 2
  let deficit (p : ℝ × ℝ × ℝ) := p.1 * p.2.2
  let mean (p : ℝ × ℝ × ℝ) := 1 - deficit p
  let x (p : ℝ × ℝ × ℝ) := rho * mean p
  let j (p : ℝ × ℝ × ℝ) := p.1 * p.2.1 / mean p
  let coef (p : ℝ × ℝ × ℝ) := 24 * (x p) ^ 3 - 42 * (x p) ^ 2 + 20 * x p - 8
  let denom (p : ℝ × ℝ × ℝ) := 2 * (mean p) ^ 6 * (1 - x p) ^ 2 * (1 - (j p) ^ 2) ^ 4
  let F (p : ℝ × ℝ × ℝ) := p.2.1 * (p.2.2 * q (deficit p)
    + p.1 * p.2.1 ^ 2 * coef p / (mean p) ^ 2
    - p.1 ^ 3 * p.2.1 ^ 4 * (x p) ^ 2 / (mean p) ^ 4) / denom p
  let p₀ : ℝ × ℝ × ℝ := (0, z, z)
  let p (t : ℝ) : ℝ × ℝ × ℝ := (t, gapRatio t, deficitRatio t)
  have hMean0 : mean p₀ ≠ 0 := by simp [mean, deficit, p₀]
  have hDen0 : denom p₀ ≠ 0 := by
    simp [denom, mean, deficit, x, j, p₀, (sub_pos.mpr hrho.2).ne']
  have hF : ContinuousAt F p₀ := by
    dsimp [F]
    fun_prop (disch := first | exact hMean0 | exact pow_ne_zero _ hMean0 | exact hDen0)
  have hValue : F p₀ = rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2) := by
    simp [F, q, slope, deficit, mean, x, j, denom, p₀]
    ring
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hP : Tendsto p (𝓝[>] 0) (𝓝 p₀) := hT.prodMk_nhds (hGap.prodMk_nhds hDeficit)
  have hm : Tendsto m (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hT.mul hDeficit)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa using hT.mul hGap
  have hDiff : Tendsto (fun t => m t - |g t|) (𝓝[>] 0) (𝓝 1) := by
    simpa using hm.sub hg.abs
  have hCap : Tendsto (fun t => rho * m t) (𝓝[>] 0) (𝓝 rho) := by
    simpa using tendsto_const_nhds.mul hm
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hRatioPos := hDeficit.eventually (Ioi_mem_nhds hz)
  have hDiffPos := hDiff.eventually (Ioi_mem_nhds zero_lt_one)
  have hCapLt := hCap.eventually (Iio_mem_nhds hrho.2)
  rw [← hValue]
  refine (hF.tendsto.comp hP).congr' ?_
  filter_upwards [hPos, hRatioPos, hDiffPos, hCapLt] with t ht hrt hdt hct
  have hAbs : |g t| < m t := sub_pos.mp hdt
  have hMean : 0 < m t := (abs_nonneg _).trans_lt hAbs
  have hCapAt : rho * m t < 1 := hct
  have hDefPos : 0 < t * deficitRatio t := mul_pos ht hrt
  have hSlope : -anchorRadialNumerator (x (p t)) =
      (t * deficitRatio t) * q (t * deficitRatio t) := by
    have h := (div_eq_iff hDefPos.ne').mp (radial_numerator_slope hRoot hDefPos.ne')
    change -anchorRadialNumerator (rho * (1 - t * deficitRatio t)) = _ at h
    change -anchorRadialNumerator (rho * (1 - t * deficitRatio t)) = _
    rw [h]
    unfold q slope
    ring
  change F (p t) = coordinateMixed (normalizeCost 1 0 0 rho) (m t - g t, m t + g t) / t ^ 2
  rw [anchor_mixed hMean hAbs hCapAt]
  unfold mixedCoefficient
  change F (p t) = (g t) * ((-anchorRadialNumerator (x (p t)) + coef (p t) * (j (p t)) ^ 2 -
    (x (p t)) ^ 2 * (j (p t)) ^ 4) / denom (p t)) / t ^ 2
  rw [hSlope]
  have hJ : (j (p t)) ^ 2 < 1 := by
    have hh : |g t / m t| < 1 := by
      rwa [abs_div, abs_of_pos hMean, div_lt_one hMean]
    simpa only [sq_abs, one_pow] using (sq_lt_sq₀ (abs_nonneg (g t / m t)) zero_le_one).2 hh
  have hDen : denom (p t) ≠ 0 := by
    unfold denom
    apply ne_of_gt
    have hX : 0 < 1 - x (p t) := sub_pos.mpr hCapAt
    have hY : 0 < 1 - (j (p t)) ^ 2 := sub_pos.mpr hJ
    have hMeanAt : 0 < mean (p t) := hMean
    positivity
  unfold F j
  have hMeanNe : mean (p t) ≠ 0 := hMean.ne'
  dsimp only [p, g]
  field_simp [hMeanNe, hDen, ht.ne']
  ring

private theorem outer_mixed_path {rho z : ℝ} {gapRatio deficitRatio : ℝ → ℝ}
    (hrho : rho ∈ Ioo 0 1) (hz : 0 < z)
    (hGap : Tendsto gapRatio (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto deficitRatio (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) ∈
        depthTriangle 1) :
    Tendsto (fun t : ℝ => t ^ 3 * coordinateMixed (normalizeCost 0 0 1 rho)
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, eta, hEta, h⟩ := finite_scale_gap_comparison hrho
  let x (t : ℝ) :=
    (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t)
  let deficit (t : ℝ) := 1 - (x t).1
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hDef : Tendsto deficit (𝓝[>] 0) (𝓝 0) := by
    have hh := hT.mul (hGap.add hDeficit)
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [] with t
    unfold deficit x
    ring
  have hBound : Tendsto (fun t => C * deficit t / (gapRatio t) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := C)).mul hDef).div (hGap.pow 3) (pow_ne_zero _ hz.ne')
    change Tendsto (fun t => C * deficit t / (gapRatio t) ^ 3) (𝓝[>] 0) (𝓝 (C * 0 / z ^ 3)) at hh
    simpa only [mul_zero, zero_div] using hh
  apply squeeze_zero_norm' _ hBound
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hNear := hDef.eventually (Iio_mem_nhds hEta)
  have hGapPos := hGap.eventually (Ioi_mem_nhds hz)
  filter_upwards [hPos, hNear, hGapPos, hFeas] with t ht hte hrt hxt
  have hrt' : 0 < gapRatio t := hrt
  let g := t * gapRatio t
  have hg : 0 < g := mul_pos ht hrt'
  have hDepth : x t ∈ depthTriangle 1 := hxt
  have hWindow : |rho - rho| + 1 - (x t).1 < eta := by
    simpa only [sub_self, abs_zero, zero_add] using hte
  have hHalfGap : halfGap (x t) = g := by unfold halfGap x g; ring
  let f := lineHessian (normalizeCost 0 0 1 rho) (x t)
  have hDir (d : ℝ × ℝ) (hd : euclideanSquare d = 1) (hSum : d.1 + d.2 = 1) :
      |g ^ 3 * f d - leadingGap rho 1 / 2| ≤ C * deficit t := by
    have h0 := h hrho hDepth.1 hDepth.2.1 hDepth.2.2
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hWindow d hd
    change |(halfGap (x t)) ^ 3 * (0 * lineHessian (normalizeCost 0 1 0 rho) (x t) d+
      (1 - 0) * f d) - leadingGap rho 1 * (1 - (d.1 + d.2) ^ 2 / 2)| ≤
      C * (|rho - rho| + 1 - (x t).1) at h0
    rw [hHalfGap, hSum] at h0
    norm_num only [zero_mul, sub_zero, one_mul, zero_add, one_pow, sub_self, abs_zero] at h0
    convert h0 using 2
    ring
  have h0 := hDir (0, 1) (by norm_num [euclideanSquare]) (by norm_num)
  have h1 := hDir (1, 0) (by norm_num [euclideanSquare]) (by norm_num)
  have hTri := (abs_sub (g ^ 3 * f (0, 1) - leadingGap rho 1 / 2)
    (g ^ 3 * f (1, 0) - leadingGap rho 1 / 2)).trans (add_le_add h0 h1)
  change ‖t ^ 3 * ((f (0, 1) - f (1, 0)) / 2)‖ ≤ C * deficit t / (gapRatio t) ^ 3
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht _)]
  have hEq : g ^ 3 * f (0, 1) - leadingGap rho 1 / 2 - (g ^ 3 * f (1, 0) - leadingGap rho 1 / 2) =
      g ^ 3 * (f (0, 1) - f (1, 0)) := by ring
  rw [hEq, abs_mul, abs_of_pos (pow_pos hg _)] at hTri
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hQuot := (le_div_iff₀ (pow_pos hg 3)).2 (by nlinarith only [hTri] :
    |f (0, 1) - f (1, 0)| * g ^ 3 ≤ 2 * C * deficit t)
  calc
    _ ≤ t ^ 3 * ((2 * C * deficit t / g ^ 3) / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hQuot (by norm_num)) (pow_nonneg ht.le _)
    _ = _ := by
      dsimp [g]
      field_simp [ht.ne', hrt'.ne']

private theorem diagonal_path {rho z : ℝ} {gapRatio deficitRatio : ℝ → ℝ}
    (hrho : rho ∈ Ioo 0 1) (hz : 0 < z)
    (hGap : Tendsto gapRatio (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto deficitRatio (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) ∈
        depthTriangle 1)
    {d : ℝ × ℝ} (hd : euclideanSquare d = 1) :
    Tendsto (fun t : ℝ => lineHessian (normalizeCost 1 0 (t ^ 5) rho)
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) d)
      (𝓝[>] 0) (𝓝 (lineHessian (normalizeCost 1 0 0 rho) (1, 1) d)) := by
  let x (t : ℝ) :=
    (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t)
  let lo (t : ℝ) := 1 - (x t).1
  let outer (t : ℝ) := lineHessian (normalizeCost 0 0 1 rho) (x t) d
  let anchor (t : ℝ) := lineHessian (normalizeCost 1 0 0 rho) (x t) d
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmallGap := hT.mul hGap
  have hSmallDeficit := hT.mul hDeficit
  simp only [zero_mul] at hSmallGap hSmallDeficit
  have hMean : Tendsto (fun t => 1 - t * deficitRatio t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hSmallDeficit
  have hLo : Tendsto lo (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (hMean.sub hSmallGap)
    simpa only [sub_zero, sub_self] using hh
  have hX : Tendsto x (𝓝[>] 0) (𝓝 ((1, 1) : ℝ × ℝ)) := by
    simpa only [sub_zero, add_zero] using (hMean.sub hSmallGap).prodMk_nhds (hMean.add hSmallGap)
  have hDom : (rho, ((1 : ℝ), (1 : ℝ))) ∈ PureAnchorCurvatureLimit.anchorDomain :=
    ⟨zero_lt_one, zero_lt_one, by linarith only [hrho.2]⟩
  have hAnchor : Tendsto anchor (𝓝[>] 0) (𝓝 (lineHessian (normalizeCost 1 0 0 rho) (1, 1) d)) :=
    by
      have hInput : Tendsto (fun t => (rho, x t, d)) (𝓝[>] 0) (𝓝 (rho, ((1 : ℝ), (1 : ℝ)), d)) :=
        (tendsto_const_nhds (x := rho)).prodMk_nhds
          (hX.prodMk_nhds (tendsto_const_nhds (x := d)))
      let read (p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
        lineHessian (normalizeCost 1 0 0 p.1) p.2.1 p.2.2
      have hRead : ContinuousAt read (rho, ((1 : ℝ), (1 : ℝ)), d) :=
        PureAnchorCurvatureLimit.anchorHessian_continuousAt hDom
      have hCompose := hRead.tendsto.comp hInput
      change Tendsto anchor (𝓝[>] 0) (𝓝 (read (rho, ((1 : ℝ), (1 : ℝ)), d))) at hCompose
      exact hCompose
  obtain ⟨C, hC, eta, hEta, h⟩ := finite_scale_gap_comparison hrho
  let L := leadingGap rho 1 * (1 - (d.1 + d.2) ^ 2 / 2)
  let regular (t : ℝ) := (t * gapRatio t) ^ 3 * outer t
  have hRegular : Tendsto regular (𝓝[>] 0) (𝓝 L) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hBound : Tendsto (fun t => C * lo t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hLo
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
    filter_upwards [hLo.eventually (Iio_mem_nhds hEta), hFeas] with t ht hx
    have hx' : x t ∈ depthTriangle 1 := hx
    have hWindow : |rho - rho| + 1 - (x t).1 < eta := by
      simpa only [sub_self, abs_zero, zero_add] using ht
    have hHalfGap : halfGap (x t) = t * gapRatio t := by unfold halfGap x; ring
    have hh := h hrho hx'.1 hx'.2.1 hx'.2.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hWindow d hd
    change |(halfGap (x t)) ^ 3 * (0 * lineHessian (normalizeCost 0 1 0 rho) (x t) d+
      (1 - 0) * outer t) - L| ≤ C * (|rho - rho| + 1 - (x t).1) at hh
    simpa only [regular, Real.norm_eq_abs, hHalfGap, zero_mul, zero_add, sub_zero, one_mul,
      sub_self, abs_zero, lo] using hh
  have hFactor : Tendsto (fun t => t ^ 2 / (gapRatio t) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hh := (hT.pow 2).div (hGap.pow 3) (pow_ne_zero _ hz.ne')
    change Tendsto (fun t => t ^ 2 / (gapRatio t) ^ 3) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2 / z ^ 3)) at hh
    simpa using hh
  have hOuter : Tendsto (fun t => t ^ 5 * outer t) (𝓝[>] 0) (𝓝 0) := by
    have hh := hFactor.mul hRegular
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hGap.eventually (Ioi_mem_nhds hz)] with t ht
    have ht' : 0 < gapRatio t := ht
    change (t ^ 2 / (gapRatio t) ^ 3) * ((t * gapRatio t) ^ 3 * outer t) = t ^ 5 * outer t
    field_simp [ht'.ne']
  have hh := hAnchor.add hOuter
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [hFeas] with t ht
  have hp : (x t, d) ∈ cappedUnitDirections := ⟨ht, hd⟩
  have hAdd := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hrho.1, hrho.2.le⟩ hp
  simpa only [anchor, outer, zero_mul, add_zero] using hAdd.symm

theorem direction_norm (a b : ℝ) :
    euclideanSquare (a • meanDirection + b • gapDirection) = a ^ 2 + b ^ 2 := by
  let s := Real.sqrt 2 / 2
  have hs : s ^ 2 = 1 / 2 := half_sqrt_two_sq
  change (a * s + b * (-s)) ^ 2 + (a * s + b * s) ^ 2 = _
  linear_combination (2 * (a ^ 2 + b ^ 2)) * hs

private theorem direction_basis_image :
    (fun p : ℝ × ℝ => p.1 • meanDirection + p.2 • gapDirection) ''
    {p : ℝ × ℝ | euclideanSquare p = 1} = {p | euclideanSquare p = 1} := by
  ext d
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    change euclideanSquare (a • meanDirection + b • gapDirection) = 1
    rw [direction_norm]
    exact hp
  · intro hd
    let s := Real.sqrt 2 / 2
    have hs : s ^ 2 = 1 / 2 := half_sqrt_two_sq
    let a := s * (d.1 + d.2)
    let b := s * (d.2 - d.1)
    have hD : a • meanDirection + b • gapDirection = d := by
      apply Prod.ext
      · change a * s + b * (-s) = d.1
        dsimp [a, b]
        linear_combination (2 * d.1) * hs
      · change a * s + b * s = d.2
        dsimp [a, b]
        linear_combination (2 * d.2) * hs
    refine ⟨(a, b),?_, hD⟩
    rw [← hD, Set.mem_ofPred_eq, direction_norm] at hd
    exact hd

private theorem mixed_path {rho z : ℝ} {gapRatio deficitRatio : ℝ → ℝ}
    (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z)
    (hGap : Tendsto gapRatio (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto deficitRatio (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) ∈
        depthTriangle 1) :
    Tendsto (fun t : ℝ => coordinateMixed (normalizeCost 1 0 (t ^ 5) rho)
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) / t ^ 2)
      (𝓝[>] 0) (𝓝 (rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2))) := by
  have hA := anchor_mixed_path hrho hRoot hz hGap hDeficit
  have hJ := outer_mixed_path hrho hz hGap hDeficit hFeas
  have hSum := hA.add hJ
  rw [add_zero] at hSum
  apply hSum.congr'
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hFeas, hPos] with t hxt ht
  let x := (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t)
  have hd₀ : (x, ((0, 1) : ℝ × ℝ)) ∈ cappedUnitDirections :=
    ⟨hxt, by norm_num [euclideanSquare]⟩
  have hd₁ : (x, ((1, 0) : ℝ × ℝ)) ∈ cappedUnitDirections :=
    ⟨hxt, by norm_num [euclideanSquare]⟩
  have hCap : rho ∈ Ioc 0 1 := ⟨hrho.1, hrho.2.le⟩
  have h0 := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) hCap hd₀
  have h1 := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) hCap hd₁
  simp only [zero_mul, add_zero] at h0 h1
  change coordinateMixed (normalizeCost 1 0 0 rho) x / t ^ 2+
    t ^ 3 * coordinateMixed (normalizeCost 0 0 1 rho) x =
      coordinateMixed (normalizeCost 1 0 (t ^ 5) rho) x / t ^ 2
  unfold coordinateMixed
  rw [h0, h1]
  field_simp [ht.ne']
  ring

private theorem direction_gain_along_path {rho z : ℝ} {gapRatio deficitRatio : ℝ → ℝ}
    (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z)
    (hGap : Tendsto gapRatio (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto deficitRatio (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t) ∈
        depthTriangle 1) :
    let x (t : ℝ) :=
    (1 - t * deficitRatio t - t * gapRatio t, 1 - t * deficitRatio t + t * gapRatio t)
    let H t := lineHessian (normalizeCost 1 0 (t ^ 5) rho) (x t)
    let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
    let G := lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection
    Tendsto (fun t => (H t gapDirection - sInf (H t '' {d | euclideanSquare d = 1})) / t ^ 4)
      (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
  intro x H K G
  let B t := coordinateMixed (normalizeCost 1 0 (t ^ 5) rho) (x t)
  let D t := H t meanDirection - H t gapDirection
  have hG : 0 < G := positive_collision_separation hrho.2
  have hD : Tendsto D (𝓝[>] 0) (𝓝 G) :=
    (diagonal_path hrho hz hGap hDeficit hFeas mean_direction_unit).sub
      (diagonal_path hrho hz hGap hDeficit hFeas gap_direction_unit)
  have hB2 : Tendsto (fun t => B t / t ^ 2) (𝓝[>] 0) (𝓝 K) :=
    mixed_path hrho hRoot hz hGap hDeficit hFeas
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hh := hB2.mul (hT.pow 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hh
    apply hh.congr'
    filter_upwards [hPos] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
  let r t := Real.sqrt ((D t) ^ 2 + 4 * (B t) ^ 2)
  have hR : Tendsto r (𝓝[>] 0) (𝓝 G) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hD.pow 2).add ((tendsto_const_nhds (x := (4 : ℝ))).mul (hB.pow 2)))
    change Tendsto r (𝓝[>] 0) (𝓝 (Real.sqrt (G ^ 2 + 4 * (0 : ℝ) ^ 2))) at hh
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, Real.sqrt_sq hG.le] using hh
  have hDen : G + G ≠ 0 := (add_pos hG hG).ne'
  have hGain := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hB2.pow 2)).div (hR.add hD) hDen
  have hLimit : 2 * K ^ 2 / (G + G) = K ^ 2 / G := by field_simp [hG.ne']; ring
  rw [hLimit] at hGain
  apply hGain.congr'
  filter_upwards [hD.eventually (Ioi_mem_nhds hG), hFeas, hPos] with t hdt hx ht
  have hx' : x t ∈ depthTriangle 1 := hx
  have hdt' : 0 < D t := hdt
  have hDiag : H t gapDirection < H t meanDirection := sub_pos.mp hdt'
  let E := 2 * (B t) ^ 2 / (r t + D t)
  have hBasis (a b : ℝ) : H t (a • meanDirection + b • gapDirection) =
      H t meanDirection * a ^ 2 + 2 * B t * a * b + H t gapDirection * b ^ 2 :=
    recovery_basis_quadratic (w := t ^ 5) ⟨hrho.1.le, hrho.2.le⟩ hx' a b
  obtain ⟨_, _, hUnit, hEq, hMin⟩ := exact_directional_minimum (B := B t) hDiag
  let s := Real.sqrt ((B t) ^ 2 + (D t + E) ^ 2)
  let a := -B t / s
  let b := (D t + E) / s
  have hLeast : IsLeast (H t '' {d | euclideanSquare d = 1}) (H t gapDirection - E) := by
    rw [← direction_basis_image, Set.image_image]
    refine ⟨⟨(a, b), hUnit, (hBasis a b).trans hEq⟩,?_⟩
    rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    exact (hMin p q hpq).trans_eq (hBasis p q).symm
  change 2 * (B t / t ^ 2) ^ 2 / (r t + D t) =
    (H t gapDirection - sInf (H t '' {d | euclideanSquare d = 1})) / t ^ 4
  rw [hLeast.csInf_eq, sub_sub_cancel]
  have hRT : 0 < r t + D t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hdt'
  dsimp [E]
  field_simp [hRT.ne', ht.ne']

private theorem gain_on_localized_depth_path {rho z : ℝ} {x : ℝ → ℝ × ℝ}
    (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (hz : 0 < z)
    (hGap : Tendsto (fun t => ((x t).2 - (x t).1) / 2 / t) (𝓝[>] 0) (𝓝 z))
    (hDeficit : Tendsto (fun t => (1 - ((x t).1 + (x t).2) / 2) / t) (𝓝[>] 0) (𝓝 z))
    (hFeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ depthTriangle 1) :
    let H t := lineHessian (normalizeCost 1 0 (t ^ 5) rho) (x t)
    let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
    let G := lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection
    Tendsto (fun t => (H t gapDirection - sInf (H t '' {d | euclideanSquare d = 1})) / t ^ 4)
      (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
  intro H K G
  let g t := ((x t).2 - (x t).1) / 2 / t
  let m t := (1 - ((x t).1 + (x t).2) / 2) / t
  let p (t : ℝ) : ℝ × ℝ := (1 - t * m t - t * g t, 1 - t * m t + t * g t)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hEq : p =ᶠ[𝓝[>] (0 : ℝ)] x := by
    filter_upwards [hPos] with t ht
    apply Prod.ext <;> dsimp [p, m, g] <;> field_simp [ht.ne'] <;> ring
  have hP : ∀ᶠ t : ℝ in 𝓝[>] 0, p t ∈ depthTriangle 1 := by
    filter_upwards [hEq, hFeas] with t hp hx
    rwa [hp]
  have hh := direction_gain_along_path hrho hRoot hz hGap hDeficit hP
  apply hh.congr'
  filter_upwards [hEq] with t ht
  change (lineHessian (normalizeCost 1 0 (t ^ 5) rho) (p t) gapDirection -
    sInf (lineHessian (normalizeCost 1 0 (t ^ 5) rho) (p t) '' {d | euclideanSquare d = 1})) /
      t ^ 4 =
    (H t gapDirection - sInf (H t '' {d | euclideanSquare d = 1})) / t ^ 4
  rw [ht]

private theorem ratios_of_localization {x : ℝ → ℝ × ℝ} {delta : ℝ → ℝ} {C z : ℝ}
    (hz : 0 < z) (hDelta : Tendsto delta (𝓝[>] 0) (𝓝 0))
    (hLoc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |((x t).2 - (x t).1) / 2 / (t * z) - 1| +
        |((x t).1 + (x t).2) / 2 - (1 - t * z)| / (t * z) ≤ C * Real.sqrt (delta t)) :
    Tendsto (fun t => ((x t).2 - (x t).1) / 2 / t) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => (1 - ((x t).1 + (x t).2) / 2) / t) (𝓝[>] 0) (𝓝 z) := by
  let g t := ((x t).2 - (x t).1) / 2
  let m t := ((x t).1 + (x t).2) / 2
  have hSqrt : Tendsto (fun t => Real.sqrt (delta t)) (𝓝[>] 0) (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hDelta
    change Tendsto (fun t => Real.sqrt (delta t)) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) at hh
    simpa only [Real.sqrt_zero] using hh
  have hZero : Tendsto (fun t => z * (C * Real.sqrt (delta t))) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := z)).mul ((tendsto_const_nhds (x := C)).mul hSqrt)
    simpa only [mul_zero] using hh
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hZero
    filter_upwards [hLoc, htPos] with t h ht
    change |g t / (t * z) - 1|+|m t - (1 - t * z)| / (t * z) ≤ _ at h
    have hOnly : |g t / (t * z) - 1| ≤ C * Real.sqrt (delta t) :=
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (mul_nonneg ht.le hz.le))).trans h
    change ‖g t / t - z‖ ≤ _
    rw [Real.norm_eq_abs]
    have hEq : g t / t - z = z * (g t / (t * z) - 1) := by field_simp [ht.ne', hz.ne']
    rw [hEq, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left hOnly hz.le
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hZero
    filter_upwards [hLoc, htPos] with t h ht
    change |g t / (t * z) - 1|+|m t - (1 - t * z)| / (t * z) ≤ _ at h
    have hOnly : |m t - (1 - t * z)| / (t * z) ≤ C * Real.sqrt (delta t) :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans h
    change ‖(1 - m t) / t - z‖ ≤ _
    rw [Real.norm_eq_abs]
    have hEq : (1 - m t) / t - z = -(m t - (1 - t * z)) / t := by field_simp [ht.ne']; ring
    rw [hEq, abs_div, abs_neg, abs_of_pos ht]
    have hh := mul_le_mul_of_nonneg_left hOnly hz.le
    rw [show z * (|m t - (1 - t * z)| / (t * z)) = |m t - (1 - t * z)|/t by
      field_simp [ht.ne', hz.ne']] at hh
    exact hh

theorem near_minimizer_ratios {rho z P C eta : ℝ}
    {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hz : 0 < z) (hEta : 0 < eta)
    (hFeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ cappedUnitDirections)
    (hLoc : ∀ t > 0, ∀ sample ∈ cappedUnitDirections,
      let H (q : (ℝ × ℝ) × (ℝ × ℝ)) := lineHessian (normalizeCost 1 0 (t ^ 5) rho) q.1 q.2
      let Q := sInf (H '' cappedUnitDirections)
      let delta := t + (H sample - Q) / (t ^ 2 * P)
      delta < eta →
        |(sample.1.2 - sample.1.1) / 2 / (t * z) - 1| +
          |(sample.1.1 + sample.1.2) / 2 - (1 - t * z)| / (t * z) ≤ C * Real.sqrt delta)
    (hDelta : Tendsto (fun t =>
      let H (q : (ℝ × ℝ) × (ℝ × ℝ)) := lineHessian (normalizeCost 1 0 (t ^ 5) rho) q.1 q.2
      let Q := sInf (H '' cappedUnitDirections)
      t + (H (p t) - Q) / (t ^ 2 * P)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ((p t).1.2 - (p t).1.1) / 2 / t) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => (1 - ((p t).1.1 + (p t).1.2) / 2) / t) (𝓝[>] 0) (𝓝 z) := by
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine ratios_of_localization (x := fun t => (p t).1) (C := C) hz hDelta ?_
  filter_upwards [htPos, hFeas, hDelta.eventually (Iio_mem_nhds hEta)] with t ht hp hNear
  exact hLoc t ht (p t) hp hNear

private theorem restricted_trial_bound {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) :
    let A := (30 * rho ^ 2 - 33 * rho + 36) / (1 - rho)
    let D := rho * (76 - 106 * rho + 72 * rho ^ 2) / (4 * (1 - rho) ^ 2)
    let P := sInf (centeredProfile A (leadingGap rho 1) D 0 '' Ioi 0)
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (t ^ 5) rho) p.1 p.2
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    ∃ z > 0, ∃ C ≥ 0, ∃ eta > 0, ∀ t ∈ Ioo 0 eta,
      let x : ℝ × ℝ := (1 - t * z - t * z, 1 - t * z + t * z)
      x ∈ depthTriangle 1 ∧ H t (x, gapDirection) - I t ≤ C * t * (t ^ 2 * P) := by
  intro A D P H I
  obtain ⟨C₁, hC₁, eta₁, hEta₁, hInf⟩ := finite_scale_weak_gap_infimum hRoot
  obtain ⟨y, hy, C₂, hC₂, eta₂, hEta₂, hTrial⟩ := (finite_scale_weighted_comparison hRoot).2
  let z := y 0
  have hz : 0 < z := (hy 0).1
  have hs : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨z, hz, C₁ + C₂, add_nonneg hC₁ hC₂, min eta₁ eta₂, lt_min hEta₁ hEta₂,?_⟩
  intro t ht x
  have h1 := hInf hrho ht.1 hs (by simpa using ht.2.trans_le (min_le_left _ _))
  have h2 := hTrial hrho ht.1 hs (by simpa using ht.2.trans_le (min_le_right _ _))
  simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add, min_self,
    max_eq_right (hy 0).1.le,
    mul_zero, sub_zero, mul_one] at h1 h2
  obtain ⟨hP, hInfBound⟩ := h1
  have hInfBound' : |(I t - diagonalCurvature rho 1) / (t ^ 2 * P) - 1| ≤ C₁ * t := hInfBound
  have hPpos : 0 < P := hP
  have hDen : 0 < t ^ 2 * P := mul_pos (pow_pos ht.1 _) hPpos
  have hInfLower : (1 - C₁ * t) * (t ^ 2 * P) ≤ I t - diagonalCurvature rho 1 := by
    apply (le_div_iff₀ hDen).1
    linarith only [(abs_le.mp hInfBound').1]
  obtain ⟨hg, hm, hv, hTrialBound⟩ := h2
  have hx : x ∈ depthTriangle 1 := by
    refine ⟨sub_pos.mpr hm,?_, hv⟩
    dsimp [x, z]
    linarith only [hg]
  have hNeg : gapDirection = -((Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [gapDirection]
  have hH : H t (x, gapDirection) =
      H t (x, ((Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)) : ℝ × ℝ)) := by
    change lineHessian (normalizeCost 1 0 (t ^ 5) rho) x gapDirection =
      lineHessian (normalizeCost 1 0 (t ^ 5) rho) x ((Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)) : ℝ × ℝ)
    have hF := recovery_basis_quadratic (w := t ^ 5) ⟨hrho.1.le, hrho.2.le⟩ hx 0 (-1)
    have hVec : (0 : ℝ) • meanDirection + (-1 : ℝ) • gapDirection =
        ((Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)) : ℝ × ℝ) := by
      apply Prod.ext <;> simp [gapDirection]
    rw [hVec] at hF
    norm_num at hF
    exact hF.symm
  have hUpper : H t (x, ((Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)) : ℝ × ℝ)) -
      diagonalCurvature rho 1 ≤ (1 + C₂ * t) * t ^ 2 * P := hTrialBound
  rw [← hH] at hUpper
  exact ⟨hx, by nlinarith only [hUpper, hInfLower]⟩

theorem directional_approximation {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) :
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (t ^ 5) rho) p.1 p.2
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t (x, gapDirection)) '' depthTriangle 1)
    (∀ t > 0, BddBelow (H t '' cappedUnitDirections)) ∧
    (∀ t > 0, BddBelow ((fun x => H t (x, gapDirection)) '' depthTriangle 1)) ∧
    ∃ xAnti : ℝ → ℝ × ℝ, ∃ pJoint : ℝ → (ℝ × ℝ) × (ℝ × ℝ),
      ∀ t > 0, xAnti t ∈ depthTriangle 1 ∧ pJoint t ∈ cappedUnitDirections ∧
        H t (xAnti t, gapDirection) < IAnti t + t ^ 5 ∧ H t (pJoint t) < I t + t ^ 5 := by
  intro H I IAnti
  have hCap : rho ∈ Ioc 0 1 := ⟨hrho.1, hrho.2.le⟩
  have hBase (t : ℝ) (ht : 0 < t) : BddBelow (H t '' cappedUnitDirections) := by
    refine ⟨MovingCapWeakGap.capBaseline rho rho,?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hAnchor := (pure_anchor_glb_image hrho hRoot).1 ⟨p, hp, rfl⟩
    have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hCap hp
    unfold H
    rw [hessian_add_weights hCap hp, zero_mul, add_zero]
    exact hAnchor.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) hOuter))
  have hAnti (t : ℝ) (ht : 0 < t) :
      BddBelow ((fun x => H t (x, gapDirection)) '' depthTriangle 1) :=
    (hBase t ht).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, gapDirection),⟨hx, gap_direction_unit⟩, rfl⟩)
  have hDepth : ((1 / 2, 1) : ℝ × ℝ) ∈ depthTriangle 1 := ⟨by norm_num, by norm_num, le_rfl⟩
  have hDNonempty : (depthTriangle 1).Nonempty := ⟨_, hDepth⟩
  have hJoint : cappedUnitDirections.Nonempty :=
    ⟨((1 / 2, 1), gapDirection), hDepth, gap_direction_unit⟩
  refine ⟨hBase, hAnti,?_⟩
  have hSelect (t : ℝ) : ∃ x p, 0 < t → x ∈ depthTriangle 1 ∧ p ∈ cappedUnitDirections ∧
      H t (x, gapDirection) < IAnti t + t ^ 5 ∧ H t p < I t + t ^ 5 := by
    by_cases ht : 0 < t
    · have he : 0 < t ^ 5 := pow_pos ht _
      obtain ⟨_,⟨x, hx, rfl⟩, hX⟩ :=
        exists_lt_of_csInf_lt (hDNonempty.image (fun d => H t (d, gapDirection)))
          (lt_add_of_pos_right (IAnti t) he)
      obtain ⟨_,⟨p, hp, rfl⟩, hP⟩ :=
        exists_lt_of_csInf_lt (hJoint.image (H t)) (lt_add_of_pos_right (I t) he)
      exact ⟨x, p, fun _ => ⟨hx, hp, hX, hP⟩⟩
    · exact ⟨(0, 0), ((0, 0), (0, 0)), fun h => (ht h).elim⟩
  choose x p h using hSelect
  exact ⟨x, p, fun t ht => h t ht⟩

/-- The directional gain persists when both objectives optimize over all feasible depths. -/
theorem global_directional_gain :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30 * rho ^ 2 - 33 * rho + 36) / (1 - rho)
    let D := rho * (76 - 106 * rho + 72 * rho ^ 2) / (4 * (1 - rho) ^ 2)
    let F := centeredProfile A (leadingGap rho 1) D 0
    let P := sInf (F '' Ioi 0)
    let mean : ℝ × ℝ := (Real.sqrt 2 / 2, Real.sqrt 2 / 2)
    let gap : ℝ × ℝ := (-(Real.sqrt 2 / 2), Real.sqrt 2 / 2)
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho, t ^ 5, p.1, p.2)
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t (x, gap)) '' depthTriangle 1)
    let G := H 0 ((1, 1), mean) - H 0 ((1, 1), gap)
    0 < G ∧ ∃ z > 0, F z = P ∧
      let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
      K < 0 ∧ Tendsto (fun t => (IAnti t - I t) / t ^ 4) (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
  intro readH rho hRoot A D F P mean gap H I IAnti G
  obtain ⟨_, hInterval, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224 / 100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨y, hy, C, hC, eta, hEta, hLoc⟩ := (finite_scale_weak_gap_localization hRoot).2
  let z := y 0
  have hz : 0 < z := (hy 0).1
  have hP : 0 < P := (hy 0).2.1
  have hMin : F z = P := (hy 0).2.2
  have hG : G = lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection := by
    dsimp only [G, H, readH]
    rw [zero_pow (by decide : (5 : ℕ) ≠ 0)]
    rfl
  have hSigns := SignedDirectionGain.signed_directional_gain hRoot hz
  refine ⟨hG.symm ▸ positive_collision_separation hrho.2, z, hz, hMin, hSigns.2.1,?_⟩
  obtain ⟨hJointBdd, hAntiBdd, xAnti, pJoint, hApprox⟩ := directional_approximation hrho hRoot
  obtain ⟨zTrial, _, CTrial, hCTrial, etaTrial, hEtaTrial, hTrial⟩ :=
    restricted_trial_bound hrho hRoot
  let pAnti (t : ℝ) := (xAnti t, gapDirection)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hFeas : ∀ t > 0, pAnti t ∈ cappedUnitDirections ∧ pJoint t ∈ cappedUnitDirections := by
    intro t ht
    exact ⟨⟨(hApprox t ht).1, gap_direction_unit⟩, (hApprox t ht).2.1⟩
  have hRecover : ∀ᶠ t : ℝ in 𝓝[>] 0, IAnti t - I t ≤ CTrial * t * (t ^ 2 * P) := by
    filter_upwards [hPos, hT.eventually (Iio_mem_nhds hEtaTrial)] with t ht htEta
    let x : ℝ × ℝ := (1 - t * zTrial - t * zTrial, 1 - t * zTrial + t * zTrial)
    obtain ⟨hx, hBound⟩ := hTrial t ⟨ht, htEta⟩
    have hLe : IAnti t ≤ H t (x, gap) := csInf_le (hAntiBdd t ht) ⟨x, hx, rfl⟩
    exact (sub_le_sub_right hLe _).trans hBound
  let delta (p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) := t + (H t (p t) - I t) / (t ^ 2 * P)
  have hDelta (p : ℝ → (ℝ × ℝ) × (ℝ × ℝ))
      (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ cappedUnitDirections)
      (hUpper : ∀ᶠ t : ℝ in 𝓝[>] 0, H t (p t) - I t ≤ CTrial * t * (t ^ 2 * P) + t ^ 5) :
      Tendsto (delta p) (𝓝[>] 0) (𝓝 0) := by
    have hUpperLimit : Tendsto (fun t : ℝ => t + CTrial * t + t ^ 3 / P) (𝓝[>] 0) (𝓝 0) := by
      have hh := (hT.add ((tendsto_const_nhds (x := CTrial)).mul hT)).add ((hT.pow 3).div_const P)
      simpa only [mul_zero, add_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div] using hh
    apply squeeze_zero' _ _ hUpperLimit
    · filter_upwards [hPos, hp] with t ht hpt
      have hLow : I t ≤ H t (p t) := csInf_le (hJointBdd t ht) ⟨p t, hpt, rfl⟩
      exact add_nonneg ht.le (div_nonneg (sub_nonneg.mpr hLow) (mul_nonneg (sq_nonneg _) hP.le))
    · filter_upwards [hPos, hUpper] with t ht hBound
      have hDen : 0 < t ^ 2 * P := mul_pos (pow_pos ht _) hP
      change t + (H t (p t) - I t) / (t ^ 2 * P) ≤ t + CTrial * t + t ^ 3 / P
      have hEq : t + CTrial * t + t ^ 3 / P =
          t + (CTrial * t * (t ^ 2 * P) + t ^ 5) / (t ^ 2 * P) := by
        field_simp [ht.ne', hP.ne']
        ring
      rw [hEq]
      exact add_le_add (le_refl t) (div_le_div_of_nonneg_right hBound hDen.le)
  have hPFeas : ∀ᶠ t : ℝ in 𝓝[>] 0, pAnti t ∈ cappedUnitDirections :=
    hPos.mono fun t ht => (hFeas t ht).1
  have hQFeas : ∀ᶠ t : ℝ in 𝓝[>] 0, pJoint t ∈ cappedUnitDirections :=
    hPos.mono fun t ht => (hFeas t ht).2
  have hDeltaA : Tendsto (delta pAnti) (𝓝[>] 0) (𝓝 0) := by
    apply hDelta pAnti hPFeas
    filter_upwards [hPos, hRecover] with t ht hrec
    change H t (xAnti t, gap) - I t ≤ CTrial * t * (t ^ 2 * P) + t ^ 5
    have hApp : H t (xAnti t, gap) < IAnti t + t ^ 5 := (hApprox t ht).2.2.1
    linarith only [hApp, hrec]
  have hDeltaJ : Tendsto (delta pJoint) (𝓝[>] 0) (𝓝 0) := by
    apply hDelta pJoint hQFeas
    filter_upwards [hPos] with t ht
    have hApp : H t (pJoint t) < I t + t ^ 5 := (hApprox t ht).2.2.2
    have hExtra : 0 ≤ CTrial * t * (t ^ 2 * P) := by positivity
    linarith only [hExtra, hApp]
  have hLocal (t : ℝ) (ht : 0 < t) (p : (ℝ × ℝ) × (ℝ × ℝ))
      (hp : p ∈ cappedUnitDirections) :
      t + (H t p - I t) / (t ^ 2 * P) < eta →
        |(p.1.2 - p.1.1) / 2 / (t * z) - 1|+|(p.1.1 + p.1.2) / 2 - (1 - t * z)| / (t * z) ≤
          C * Real.sqrt (t + (H t p - I t) / (t ^ 2 * P)) := by
    have h0 := hLoc hrho ht (show (0 : ℝ) ∈ Icc 0 1 by norm_num) p hp
    simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add,
      max_eq_right (hy 0).1.le, mul_zero, sub_zero, mul_one] at h0
    exact fun hn => (h0 hn).1
  have hRatioA := near_minimizer_ratios hz hEta hPFeas hLocal hDeltaA
  have hRatioJ := near_minimizer_ratios hz hEta hQFeas hLocal hDeltaJ
  let L (t : ℝ) (x : ℝ × ℝ) := sInf ((fun d => H t (x, d)) '' {d | euclideanSquare d = 1})
  let gain (x : ℝ → ℝ × ℝ) (t : ℝ) := (H t (x t, gap) - L t (x t)) / t ^ 4
  let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
  have hGainA : Tendsto (gain xAnti) (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
    have hh := gain_on_localized_depth_path hrho hRoot hz hRatioA.1 hRatioA.2
      (hPFeas.mono fun _ h => h.1)
    rw [hG]
    exact hh
  have hGainJ : Tendsto (gain (fun t => (pJoint t).1)) (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
    have hh := gain_on_localized_depth_path hrho hRoot hz hRatioJ.1 hRatioJ.2
      (hQFeas.mono fun _ h => h.1)
    rw [hG]
    exact hh
  have hLimit₁ : Tendsto (fun t => gain xAnti t - t) (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
    simpa only [sub_zero] using hGainA.sub hT
  have hLimit₂ : Tendsto (fun t => gain (fun t => (pJoint t).1) t + t)
      (𝓝[>] 0) (𝓝 (K ^ 2 / G)) := by
    simpa only [add_zero] using hGainJ.add hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLimit₁ hLimit₂
  · filter_upwards [hPos] with t ht
    have hDen : 0 < t ^ 4 := pow_pos ht _
    have hX : xAnti t ∈ depthTriangle 1 := (hApprox t ht).1
    have hApp : H t (xAnti t, gap) < IAnti t + t ^ 5 := (hApprox t ht).2.2.1
    have hMin : I t ≤ L t (xAnti t) := by
      apply le_csInf ((show {d : ℝ × ℝ | euclideanSquare d = 1}.Nonempty from
        ⟨gapDirection, gap_direction_unit⟩).image _)
      rintro _ ⟨d, hd, rfl⟩
      exact csInf_le (hJointBdd t ht) ⟨(xAnti t, d),⟨hX, hd⟩, rfl⟩
    change (H t (xAnti t, gap) - L t (xAnti t)) / t ^ 4 - t ≤ (IAnti t - I t) / t ^ 4
    calc
      _ = (H t (xAnti t, gap) - L t (xAnti t) - t ^ 5) / t ^ 4 := by
        field_simp [ht.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hApp, hMin]) hDen.le
  · filter_upwards [hPos] with t ht
    have hDen : 0 < t ^ 4 := pow_pos ht _
    have hX : (pJoint t).1 ∈ depthTriangle 1 := (hApprox t ht).2.1.1
    have hp : pJoint t ∈ cappedUnitDirections := (hApprox t ht).2.1
    have hApp : H t (pJoint t) < I t + t ^ 5 := (hApprox t ht).2.2.2
    have hAnti : IAnti t ≤ H t ((pJoint t).1, gap) :=
      csInf_le (hAntiBdd t ht) ⟨(pJoint t).1, hX, rfl⟩
    have hSlice : BddBelow ((fun d => H t ((pJoint t).1, d)) '' {d | euclideanSquare d = 1}) :=
      (hJointBdd t ht).mono (by
        rintro _ ⟨d, hd, rfl⟩
        exact ⟨((pJoint t).1, d),⟨hX, hd⟩, rfl⟩)
    have hMin : L t (pJoint t).1 ≤ H t (pJoint t) :=
      csInf_le hSlice ⟨(pJoint t).2, hp.2, rfl⟩
    change (IAnti t - I t) / t ^ 4 ≤ (H t ((pJoint t).1, gap) - L t (pJoint t).1) / t ^ 4 + t
    calc
      _ ≤ (H t ((pJoint t).1, gap) - L t (pJoint t).1 + t ^ 5) / t ^ 4 :=
        div_le_div_of_nonneg_right (by linarith only [hAnti, hApp, hMin]) hDen.le
      _ = _ := by field_simp [ht.ne']

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
