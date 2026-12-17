/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakAnchorCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakAnchorCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Continuity]
   utility: none
   digest: A weak anchor weight gives fifth-root laws for curvature and depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Fifth-root asymptotics of the capped Hessian near the pure outer boundary. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit

private theorem weak_anchor_profile_gap {a b r₀ r : ℝ}
    (hr₀ : r₀ ≠ 0) (hr : 0 < r) (hb : b = a * r₀ ^ 5 / 4) :
    (a * r + b / r ^ 4) - (a * r₀ + b / r₀ ^ 4) =
      a * (r - r₀) ^ 2 * (4 * r ^ 3 + 3 * r ^ 2 * r₀ + 2 * r * r₀ ^ 2 + r₀ ^ 3) / (4 * r ^ 4) := by
  rw [hb]
  field_simp [hr.ne', hr₀]
  ring

private theorem weak_anchor_outer_slope_pos (k : ℝ) :
    0 < (6 - 20 * k + 20 * k ^ 2) / (1 + k ^ 2) := by
  have hRewrite : 6 - 20 * k + 20 * k ^ 2 = 1 + 5 * (2 * k - 1) ^ 2 := by ring
  rw [hRewrite]
  positivity

private theorem weak_anchor_outer_displacement_floor {g x y : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) :
    (1 - g) * (x ^ 2 + y ^ 2) / 4 ≤
      ((1 - g) / g ^ 3) * (6 * (g * y + (1 + g) * (y - x) / 3) ^ 2 +
        (2 / 3) * (2 + g + 2 * g ^ 2) * (y - x) ^ 2) := by
  let gap := y - x
  let term := g * y + (1 + g) * gap / 3
  have hSquare : (1 + g) ^ 2 ≤ (4 : ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg₁) (by positivity : 0 ≤ 3 + g)]
  have hG2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg₁
  have hNorm : g ^ 2 * (x ^ 2 + y ^ 2) ≤ 3 * (g * y) ^ 2 + 2 * g ^ 2 * gap ^ 2 := by
    dsimp [gap]
    nlinarith only [sq_nonneg (g * (2 * y - x))]
  have hTri : (g * y) ^ 2 ≤ 2 * term ^ 2 + 2 * ((1 + g) * gap / 3) ^ 2 := by
    dsimp [term]
    nlinarith only [sq_nonneg (g * y + 2 * ((1 + g) * gap / 3))]
  have hT : ((1 + g) * gap / 3) ^ 2 ≤ (4 / 9) * gap ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hSquare (sq_nonneg gap)]
  have hCube : g ^ 3 ≤ g ^ 2 := by
    simpa only [show g ^ 3 = g ^ 2 * g by ring, mul_one]
      using mul_le_mul_of_nonneg_left hg₁ (sq_nonneg g)
  have hM := mul_le_mul_of_nonneg_right hCube (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hGapSquare := mul_le_mul_of_nonneg_right hG2 (sq_nonneg gap)
  have hBound : g ^ 3 * (x ^ 2 + y ^ 2) ≤
      4 * (6 * term ^ 2 + (2 / 3) * (2 + g + 2 * g ^ 2) * gap ^ 2) := by
    nlinarith only [hM, hNorm, hTri, hT, hGapSquare, sq_nonneg term, sq_nonneg gap,
      mul_nonneg hg.le (sq_nonneg gap), mul_nonneg (sq_nonneg g) (sq_nonneg gap)]
  have hScaled : (x ^ 2 + y ^ 2) / 4 ≤
      (6 * term ^ 2 + (2 / 3) * (2 + g + 2 * g ^ 2) * gap ^ 2) / g ^ 3 := by
    apply (le_div_iff₀ (pow_pos hg 3)).mpr
    linarith only [hBound]
  have hResult := mul_le_mul_of_nonneg_left hScaled (sub_nonneg.mpr hg₁)
  simpa only [mul_div_assoc, div_mul_eq_mul_div, term, gap] using hResult

private theorem weak_anchor_outer_boundary_excess (x y : ℝ) :
    let k := (Real.sqrt 41 - 5) / 4
    let lam := 7 - Real.sqrt 41
    2 * x ^ 2 - 8 * x * y + 12 * y ^ 2 =
      lam * (x ^ 2 + y ^ 2) + (5 + Real.sqrt 41) * (y - k * x) ^ 2 := by
  intro k lam
  have hSq := Real.sq_sqrt (show (0 : ℝ) ≤ 41 by norm_num)
  have hCross : (5 + Real.sqrt 41) * k = 4 := by
    dsimp [k]
    nlinarith only [hSq]
  have hDiag : (5 + Real.sqrt 41) * k ^ 2 = 2 - lam := by
    rw [pow_two, ← mul_assoc, hCross]
    dsimp [k, lam]
    ring
  calc
    _ = lam * (x ^ 2 + y ^ 2) + (5 + Real.sqrt 41) * y ^ 2 -
          2 * ((5 + Real.sqrt 41) * k) * x * y +
          ((5 + Real.sqrt 41) * k ^ 2) * x ^ 2 := by
      rw [hDiag, hCross]
      dsimp [lam]
      ring
    _ = _ := by ring

private theorem weak_anchor_unit_first_coordinate {k x y : ℝ}
    (hunit : x ^ 2 + y ^ 2 = 1) (hclose : (y - k * x) ^ 2 ≤ 1 / 4) :
    1 / (2 + 4 * k ^ 2) ≤ x ^ 2 := by
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hunit, hclose, sq_nonneg (y - 2 * k * x)]

private theorem weak_anchor_rayleigh_first_floor {u x y : ℝ} (hu : 0 < u) :
    4 * x ^ 2 / u ^ 4 ≤
      (6 * (u⁻¹) ^ 4 + 2 * (u⁻¹) ^ 3) * x ^ 2 +
      (4 * (u⁻¹) ^ 3 + 4 * (u⁻¹) ^ 2) * x * y +
      (2 * (u⁻¹) ^ 2 + 6 * u⁻¹) * y ^ 2 := by
  have hFloor : 4 * x ^ 2 ≤
      (6 + 2 * u) * x ^ 2 + (4 * u + 4 * u ^ 2) * x * y + (2 * u ^ 2 + 6 * u ^ 3) * y ^ 2 := by
    nlinarith only [sq_nonneg (x + u * y), mul_nonneg hu.le (sq_nonneg (x + u * y)),
      mul_nonneg hu.le (sq_nonneg (u * y))]
  apply (div_le_iff₀ (pow_pos hu 4)).mpr
  convert hFloor using 1
  field_simp [hu.ne']

private theorem weak_anchor_ratio_localization
    {s u upper value lam k x y : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hUpper : 0 < upper) (hsmall : upper * s ≤ 1)
    (hunit : x ^ 2 + y ^ 2 = 1)
    (hfloor : lam + u / 4 + (5 + Real.sqrt 41) * (y - k * x) ^ 2 +
      4 * x ^ 2 * s ^ 5 / u ^ 4 ≤ value)
    (htrial : value ≤ lam + upper * s) :
    u / s ≤ 4 * upper ∧ 4 / (upper * (2 + 4 * k ^ 2)) ≤ (u / s) ^ 4 := by
  have hAnchorNonneg : 0 ≤ 4 * x ^ 2 * s ^ 5 / u ^ 4 := by positivity
  have hDirNonneg : 0 ≤ (5 + Real.sqrt 41) * (y - k * x) ^ 2 := by positivity
  have hDir : 5 * (y - k * x) ^ 2 ≤ (5 + Real.sqrt 41) * (y - k * x) ^ 2 := by
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 41] : 5 ≤ 5 + Real.sqrt 41)
      (sq_nonneg _)
  have hClose : (y - k * x) ^ 2 ≤ 1 / 4 := by
    linarith only [hfloor, htrial, hsmall, hDir, hAnchorNonneg, hu]
  have hCoord := weak_anchor_unit_first_coordinate hunit hClose
  have hAnchor :
      4 / (2 + 4 * k ^ 2) * s ^ 5 / u ^ 4 ≤ upper * s := by
    have hFour : 4 / (2 + 4 * k ^ 2) ≤ 4 * x ^ 2 := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hCoord (show (0 : ℝ) ≤ 4 by norm_num)
    have hTerm := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFour (pow_nonneg hs.le 5)) (pow_nonneg hu.le 4)
    exact hTerm.trans (by linarith only [hfloor, htrial, hDirNonneg, hu])
  have hCross := (div_le_iff₀ (pow_pos hu 4)).mp hAnchor
  have hsCancel : 4 / (2 + 4 * k ^ 2) * s ^ 4 ≤ upper * u ^ 4 := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [hCross]
  refine ⟨(div_le_iff₀ hs).mpr (by linarith only [hfloor, htrial, hDirNonneg, hAnchorNonneg]), ?_⟩
  have hDen : 0 < 2 + 4 * k ^ 2 := by positivity
  rw [div_pow, mul_comm upper, div_mul_eq_div_div]
  apply (le_div_iff₀ (pow_pos hs 4)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hUpper).mpr
  nlinarith only [hsCancel]

private def outerEdgeRayleigh (g x y : ℝ) : ℝ :=
  outerQuadratic g (x, y)

private def anchorEdgeRayleigh (u x y : ℝ) : ℝ :=
  anchorRayleigh (x, y) u⁻¹

/-- The normalized increment extends to zero scale when the rescaled depth stays positive. -/
private def weakAnchorCorrection (r s x y : ℝ) : ℝ :=
  let g := 1 - r * s
  let linear := r / g
  let quadratic := r * (1 + g) / g ^ 2
  let cubic := r * (1 + g + g ^ 2) / g ^ 3
  6 * y ^ 2 * linear + 4 * y * (y - x) * quadratic + 2 * (y - x) ^ 2 * cubic +
    (6 / r ^ 4 + 2 * s / r ^ 3) * x ^ 2 +
    (4 * s / r ^ 3 + 4 * s ^ 2 / r ^ 2) * x * y +
    (2 * s ^ 2 / r ^ 2 + 6 * s ^ 3 / r) * y ^ 2

private theorem weak_anchor_correction_eq {r s x y : ℝ}
    (hr : r ≠ 0) (_hs : s ≠ 0) (hg : 1 - r * s ≠ 0) :
    outerEdgeRayleigh (1 - r * s) x y + s ^ 5 * anchorEdgeRayleigh (r * s) x y =
      outerEdgeRayleigh 1 x y + s * weakAnchorCorrection r s x y := by
  unfold outerEdgeRayleigh outerQuadratic anchorEdgeRayleigh anchorRayleigh weakAnchorCorrection
  dsimp only
  simp only [one_pow, div_one]
  field_simp [hr, _hs, hg]
  ring

private theorem weak_anchor_direction_moments {X : Type*} {l : Filter X}
    {k : ℝ} {x y : X → ℝ}
    (hUnit : ∀ᶠ i in l, (x i) ^ 2 + (y i) ^ 2 = 1)
    (hGap : Tendsto (fun i => y i - k * x i) l (𝓝 0)) :
    Tendsto (fun i => (x i) ^ 2) l (𝓝 (1 / (1 + k ^ 2))) ∧
    Tendsto (fun i => x i * y i) l (𝓝 (k / (1 + k ^ 2))) ∧
    Tendsto (fun i => (y i) ^ 2) l (𝓝 (k ^ 2 / (1 + k ^ 2))) := by
  let z := fun i => y i - k * x i
  have hBound : IsBoundedUnder (· ≤ ·) l (norm ∘ x) := by
    refine ⟨1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hUnit] with i hi
    change ‖x i‖ ≤ 1
    rw [Real.norm_eq_abs]
    have hSq : (x i) ^ 2 ≤ 1 := by linarith only [hi, sq_nonneg (y i)]
    have hPow : (x i) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa only [one_pow] using hSq
    exact abs_le.mpr (abs_le_of_sq_le_sq' hPow zero_le_one)
  have hProd : Tendsto (fun i => z i * x i) l (𝓝 0) :=
    NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hGap hBound
  have hDen : 0 < 1 + k ^ 2 := by positivity
  have hX : Tendsto (fun i => (x i) ^ 2) l (𝓝 (1 / (1 + k ^ 2))) := by
    have hOne : Tendsto (fun _ : X => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
    have hLimit := ((hOne.sub (hProd.const_mul (2 * k))).sub (hGap.pow 2)).div_const (1 + k ^ 2)
    refine (show Tendsto (fun i => (1 - 2 * k * (z i * x i) - (z i) ^ 2) / (1 + k ^ 2))
      l (𝓝 (1 / (1 + k ^ 2))) by simpa using hLimit).congr' ?_
    filter_upwards [hUnit] with i hi
    apply (div_eq_iff hDen.ne').mpr
    dsimp [z]
    nlinarith only [hi]
  have hXY : Tendsto (fun i => x i * y i) l (𝓝 (k / (1 + k ^ 2))) := by
    refine (show Tendsto (fun i => k * (x i) ^ 2 + z i * x i) l (𝓝 (k / (1 + k ^ 2))) by
      simpa only [mul_one_div, add_zero] using (hX.const_mul k).add hProd).congr ?_
    intro i
    dsimp [z]
    ring
  have hY : Tendsto (fun i => (y i) ^ 2) l (𝓝 (k ^ 2 / (1 + k ^ 2))) := by
    have hLimit : (1 : ℝ) - 1 / (1 + k ^ 2) = k ^ 2 / (1 + k ^ 2) := by
      field_simp [hDen.ne']
      ring
    rw [← hLimit]
    refine (tendsto_const_nhds.sub hX).congr' ?_
    filter_upwards [hUnit] with i hi
    linarith only [hi]
  exact ⟨hX, hXY, hY⟩

private def weakAnchorCorrectionMoments (p : ℝ × ℝ × (ℝ × ℝ × ℝ)) : ℝ :=
  let r := p.1
  let s := p.2.1
  let x₂ := p.2.2.1
  let xy := p.2.2.2.1
  let y₂ := p.2.2.2.2
  let g := 1 - r * s
  6 * y₂ * r / g + 4 * (y₂ - xy) * r * (1 + g) / g ^ 2 + 2 * (y₂ - 2 * xy + x₂) * r
    * (1 + g + g ^ 2) / g ^ 3 +
    (6 / r ^ 4 + 2 * s / r ^ 3) * x₂ + (4 * s / r ^ 3 + 4 * s ^ 2 / r ^ 2) * xy + (2
      * s ^ 2 / r ^ 2 + 6 * s ^ 3 / r) * y₂

private theorem weak_anchor_correction_moments (r s x y : ℝ) :
    weakAnchorCorrection r s x y = weakAnchorCorrectionMoments (r, s, x ^ 2, x * y, y ^ 2) := by
  unfold weakAnchorCorrection weakAnchorCorrectionMoments
  dsimp only
  ring

private theorem weak_anchor_correction_moments_zero (r X Y Z : ℝ) :
    weakAnchorCorrectionMoments (r, 0, X, Y, Z) = (6 * X - 20 * Y + 20 * Z) * r + 6
      * X / r ^ 4 := by
  unfold weakAnchorCorrectionMoments
  norm_num
  ring

private def transverseMomentFactor (k x y : ℝ) : ℝ × ℝ × ℝ :=
  let a := -(y + k * x) / (1 + k ^ 2)
  (a, x + k * a, -a)

private theorem correction_transverse_factor {k r s x y : ℝ}
    (hUnit : x ^ 2 + y ^ 2 = 1) :
    weakAnchorCorrectionMoments (r, s, x ^ 2, x * y, y ^ 2) -
        weakAnchorCorrectionMoments (r, s, 1 / (1 + k ^ 2), k / (1 + k ^ 2),
          k ^ 2 / (1 + k ^ 2)) =
      (y - k * x) * weakAnchorCorrectionMoments (r, s, transverseMomentFactor k x y) := by
  let z := y - k * x
  let a := -(y + k * x) / (1 + k ^ 2)
  have hDen : 1 + k ^ 2 ≠ 0 := by positivity
  have hx : x ^ 2 - 1 / (1 + k ^ 2) = z * a := by
    dsimp [z, a]
    field_simp [hDen]
    nlinarith only [hUnit]
  have hxy : x * y - k / (1 + k ^ 2) = z * (x + k * a) := by
    calc
      _ = z * x + k * (x ^ 2 - 1 / (1 + k ^ 2)) := by dsimp [z]; ring
      _ = _ := by rw [hx]; ring
  have hy : y ^ 2 - k ^ 2 / (1 + k ^ 2) = z * (-a) := by
    have hOne : 1 - k ^ 2 / (1 + k ^ 2) = 1 / (1 + k ^ 2) := by
      field_simp [hDen]
      ring
    rw [show y ^ 2 = 1 - x ^ 2 by linarith only [hUnit]]
    linarith only [hx, hOne]
  have hLinear (g : ℝ) :
      (6 * (y ^ 2 - k ^ 2 / (1 + k ^ 2)) * r / g +
        4 * ((y ^ 2 - k ^ 2 / (1 + k ^ 2)) - (x*y - k / (1 + k ^ 2))) *
          r * (1 + g) / g^2 +
        2 * ((y ^ 2 - k ^ 2 / (1 + k ^ 2)) - 2 * (x*y - k / (1 + k ^ 2)) +
          (x ^ 2 - 1 / (1 + k ^ 2))) * r * (1 + g + g^2) / g^3 +
        (6 / r^4 + 2 * s / r^3) * (x ^ 2 - 1 / (1 + k ^ 2)) +
        (4 * s / r^3 + 4 * s^2 / r^2) * (x*y - k / (1 + k ^ 2)) +
        (2 * s^2 / r^2 + 6 * s^3 / r) * (y ^ 2 - k ^ 2 / (1 + k ^ 2))) =
          z * (6 * (-a) * r / g + 4 * ((-a) - (x + k*a)) * r * (1 + g) / g^2 +
            2 * ((-a) - 2 * (x + k*a) + a) * r * (1 + g + g^2) / g^3 +
            (6 / r^4 + 2 * s / r^3) * a + (4 * s / r^3 + 4 * s^2 / r^2) * (x + k*a) +
            (2 * s^2 / r^2 + 6 * s^3 / r) * (-a)) := by
    rw [hx, hxy, hy]
    ring
  unfold weakAnchorCorrectionMoments transverseMomentFactor
  dsimp only
  convert hLinear (1 - r * s) using 1 <;> ring

private theorem transverse_moment_factor_bounded (k : ℝ) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ M > 0, ∀ {r s x y : ℝ}, r ∈ Icc lo hi → s ∈ Icc 0 (1 / (2 * hi)) →
      x ^ 2 + y ^ 2 = 1 →
      |weakAnchorCorrectionMoments (r, s, transverseMomentFactor k x y)| ≤ M := by
  let δ := (1 : ℝ) / (2 * hi)
  let K := Icc lo hi ×ˢ Icc (0 : ℝ) δ ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let F := fun p : ℝ × ℝ × (ℝ × ℝ) =>
    |weakAnchorCorrectionMoments (p.1, p.2.1, transverseMomentFactor k p.2.2.1 p.2.2.2)|
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hF : ContinuousOn F K := by
    intro p hp
    have hrPos : 0 < p.1 := hlo.trans_le hp.1.1
    have hUpper := mul_le_mul hp.1.2 hp.2.1.2 hp.2.1.1 hhi.le
    have hScale : hi * δ = 1 / 2 := by dsimp [δ]; field_simp [hhi.ne']
    have hNonzero : 1 - p.1 * p.2.1 ≠ 0 := by linarith only [hUpper, hScale]
    have hDen : 1 + k ^ 2 ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    dsimp [F, weakAnchorCorrectionMoments, transverseMomentFactor]
    fun_prop (disch := positivity)
  obtain ⟨N, hN⟩ := hK.bddAbove_image hF
  refine ⟨max 1 N, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro r s x y hr hs hUnit
  have hx : x ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith only [hUnit, sq_nonneg y]
  have hy : y ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith only [hUnit, sq_nonneg x]
  have hp : (r, s, x, y) ∈ K :=
    ⟨hr, hs, abs_le_of_sq_le_sq' hx zero_le_one, abs_le_of_sq_le_sq' hy zero_le_one⟩
  exact (hN (mem_image_of_mem F hp)).trans (le_max_right ..)


private theorem weak_anchor_uniform_correction {ι : Type*} {l : Filter ι}
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {r s : ι → ℝ}
    {mom : ι → ℝ × ℝ × ℝ} {m₀ : ℝ × ℝ × ℝ}
    (hr : ∀ᶠ i in l, r i ∈ Set.Icc lo hi) (hs : Tendsto s l (𝓝 0))
    (hsPos : ∀ᶠ i in l, 0 ≤ s i) (hm : Tendsto mom l (𝓝 m₀)) :
    Tendsto (fun i => weakAnchorCorrectionMoments (r i, s i, mom i) -
      weakAnchorCorrectionMoments (r i, 0, m₀)) l (𝓝 0) := by
  let δ := (1 : ℝ) / (2 * hi)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let t := Metric.closedBall m₀ 1
  let K := Set.Icc lo hi ×ˢ Set.Icc (0 : ℝ) δ ×ˢ t
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hc : ContinuousOn weakAnchorCorrectionMoments K := by
    intro p hp
    have hrPos : 0 < p.1 := hlo.trans_le hp.1.1
    have hUpper := mul_le_mul hp.1.2 (hp.2.1.2) hp.2.1.1 hhi.le
    have hScale : hi * δ = 1 / 2 := by dsimp [δ]; field_simp [hhi.ne']
    have hNonzero : 1 - p.1 * p.2.1 ≠ 0 := by linarith only [hUpper, hScale]
    apply ContinuousAt.continuousWithinAt
    unfold weakAnchorCorrectionMoments
    dsimp only
    fun_prop (disch := positivity)
  have hu := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc)
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨η, hη, hNear⟩ := hu e he
  have hsBound := hs.eventually_lt_const hδ
  have ht : ∀ᶠ i in l, mom i ∈ t := hm.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
  have hsNear := Metric.tendsto_nhds.mp hs η hη
  have hmNear := Metric.tendsto_nhds.mp hm η hη
  filter_upwards [hr, hsPos, hsBound, ht, hsNear, hmNear] with i hri hsi hsmall hti hηs hηm
  have hp : (r i, s i, mom i) ∈ K := ⟨hri,⟨hsi, hsmall.le⟩, hti⟩
  have hq : (r i, 0, m₀) ∈ K := ⟨hri,⟨le_rfl, hδ.le⟩, Metric.mem_closedBall_self zero_le_one⟩
  have hdist : dist (r i, s i, mom i) (r i, 0, m₀) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff, max_lt_iff]
    exact ⟨hη, hηs, hηm⟩
  have := hNear _ hp _ hq hdist
  simpa only [Real.dist_eq, sub_zero] using this

private theorem weak_anchor_profile_quadratic_bound {a b r₀ r hi : ℝ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hr : 0 < r) (hhi : r ≤ hi) (hb : b = a * r₀ ^ 5 / 4) :
    a * (r - r₀) ^ 2 / hi ≤ (a * r + b / r ^ 4) - (a * r₀ + b / r₀ ^ 4) := by
  rw [weak_anchor_profile_gap hr₀.ne' hr hb]
  calc
    _ ≤ a * (r - r₀) ^ 2 / r := div_le_div_of_nonneg_left (by positivity) hr hhi
    _ = a * (r - r₀) ^ 2 * (4 * r ^ 3) / (4 * r ^ 4) := by field_simp [hr.ne']
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      linarith only [show 0 ≤ 3 * r ^ 2 * r₀ + 2 * r * r₀ ^ 2 + r₀ ^ 3 by positivity]

private theorem weak_anchor_profile_value_and_point
    {ι : Type*} {l : Filter ι} {value r lowerError upperError : ι → ℝ}
    {a b r₀ hi : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (hb : b = a * r₀ ^ 5 / 4)
    (hr : ∀ᶠ i in l, 0 < r i ∧ r i ≤ hi)
    (hloErr : Tendsto lowerError l (𝓝 0)) (hhiErr : Tendsto upperError l (𝓝 0))
    (hlower : ∀ᶠ i in l, a * r i + b / (r i) ^ 4 + lowerError i ≤ value i)
    (hupper : ∀ᶠ i in l, value i ≤ a * r₀ + b / r₀ ^ 4 + upperError i) :
    Tendsto value l (𝓝 (a * r₀ + b / r₀ ^ 4)) ∧ Tendsto r l (𝓝 r₀) := by
  let minimum := a * r₀ + b / r₀ ^ 4
  have hMin : ∀ᶠ i in l, minimum + lowerError i ≤ value i := by
    filter_upwards [hr, hlower] with i hri hVal
    have hBound := weak_anchor_profile_quadratic_bound ha hr₀ hri.1 hri.2 hb
    have hNonneg := div_nonneg (mul_nonneg ha.le (sq_nonneg (r i - r₀)))
      (hri.1.le.trans hri.2)
    have hGap := sub_nonneg.mp (hNonneg.trans hBound)
    exact (add_le_add_left hGap _).trans hVal
  have hLo : Tendsto (fun i => minimum + lowerError i) l (𝓝 minimum) := by
    simpa only [add_zero] using tendsto_const_nhds.add hloErr
  have hHi : Tendsto (fun i => minimum + upperError i) l (𝓝 minimum) := by
    simpa only [add_zero] using tendsto_const_nhds.add hhiErr
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi hMin hupper,
    Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let H := max 1 hi
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left ..)
  have hErr : ∀ᶠ i in l, upperError i - lowerError i < a * ε ^ 2 / H :=
    (hhiErr.sub hloErr).eventually_lt_const (by simpa using (show 0 < a * ε ^ 2 / H by positivity))
  filter_upwards [hr, hlower, hupper, hErr] with i hi hl hu hErr
  have hGap := weak_anchor_profile_quadratic_bound ha hr₀ hi.1 (hi.2.trans (le_max_right 1 _)) hb
  have hFinal : a * (r i - r₀) ^ 2 / H < a * ε ^ 2 / H := by linarith only [hGap, hl, hu, hErr]
  have hSq := (mul_lt_mul_iff_right₀ ha).mp ((div_lt_div_iff_of_pos_right hH).mp hFinal)
  rw [Real.dist_eq]
  exact (sq_lt_sq.mp hSq).trans_eq (abs_of_pos hε)

private def weakAnchorEdge (u s x y : ℝ) : ℝ :=
  outerEdgeRayleigh (1 - u) x y + s ^ 5 * anchorEdgeRayleigh u x y

private theorem weak_anchor_edge_floor {u s x y : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s) (hUnit : x ^ 2 + y ^ 2 = 1) :
    let k := (Real.sqrt 41 - 5) / 4
    let lam := 7 - Real.sqrt 41
    lam + u / 4 + (5 + Real.sqrt 41) * (y - k * x) ^ 2 + 4 * x ^ 2 * s ^ 5 / u ^ 4
      ≤ weakAnchorEdge u s x y := by
  intro k lam
  let g := 1 - u
  have hg : 0 < g := sub_pos.mpr hu.2
  have hg₁ : g ≤ 1 := by dsimp [g]; linarith [hu.1]
  have hOuterEq := outerQuadratic_gap_difference hg (x, y)
  have hOuter := weak_anchor_outer_displacement_floor (g := g) (x := x) (y := y) hg hg₁
  change outerEdgeRayleigh g x y - outerEdgeRayleigh 1 x y = _ at hOuterEq
  rw [← hOuterEq, hUnit, mul_one, show 1 - g = u by dsimp [g]; ring] at hOuter
  have hBoundary : outerEdgeRayleigh 1 x y = lam + (5 + Real.sqrt 41) * (y - k * x) ^ 2 := by
    have hEq := weak_anchor_outer_boundary_excess x y
    dsimp only at hEq
    unfold outerEdgeRayleigh outerQuadratic
    norm_num
    have hExpand : 6 * y ^ 2 + 4 * y * (y - x) + 2 * (y - x) ^ 2 = 2 * x ^ 2 - 8 * x * y + 12
      * y ^ 2 := by ring
    rw [hExpand, hEq, hUnit, mul_one]
  have hAnchor := mul_le_mul_of_nonneg_left (weak_anchor_rayleigh_first_floor (x := x)
    (y := y) hu.1)
    (pow_nonneg hs.le 5)
  change s ^ 5 * (4 * x ^ 2 / u ^ 4) ≤ s ^ 5 * anchorEdgeRayleigh u x y at hAnchor
  rw [hBoundary] at hOuter
  unfold weakAnchorEdge
  change _ ≤ outerEdgeRayleigh g x y + s ^ 5 * anchorEdgeRayleigh u x y
  have hAnchor' : 4 * x ^ 2 * s ^ 5 / u ^ 4 ≤ s ^ 5 * anchorEdgeRayleigh u x y := by
    convert hAnchor using 1
    ring
  linarith only [hOuter, hAnchor']

private theorem weak_anchor_edge_asymptotic :
    let k := (Real.sqrt 41 - 5) / 4
    let lam := 7 - Real.sqrt 41
    let A := (6 - 20 * k + 20 * k ^ 2) / (1 + k ^ 2)
    let B := 6 / (1 + k ^ 2)
    let r₀ := (4 * B / A) ^ ((5 : ℝ)⁻¹)
    ∃ C > 0, ∀ {u x y value : ℝ → ℝ},
      (∀ᶠ s : ℝ in 𝓝[>] 0,
        u s ∈ Ioo 0 1 ∧ (x s) ^ 2 + (y s) ^ 2 = 1 ∧
        value s = weakAnchorEdge (u s) s (x s) (y s) ∧
        ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → value s ≤ weakAnchorEdge v s a b) →
      Tendsto (fun s => (value s - lam) / s) (𝓝[>] 0) (𝓝 ((5 / 4) * A * r₀)) ∧
      Tendsto (fun s => u s / s) (𝓝[>] 0) (𝓝 r₀) ∧
      (∀ᶠ s : ℝ in 𝓝[>] 0, |y s - k * x s| ≤ C * s) := by
  intro k lam A B r₀
  have hA : 0 < A := weak_anchor_outer_slope_pos k
  have hB : 0 < B := by dsimp [B]; positivity
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have hRoot : r₀ ^ 5 = 4 * B / A :=
    Real.rpow_inv_natCast_pow (show 0 ≤ 4 * B / A by positivity) (by decide : (5 : ℕ) ≠ 0)
  have hBal : B = A * r₀ ^ 5 / 4 := by rw [hRoot]; field_simp [hA.ne']
  have hCoeff : A * r₀ + B / r₀ ^ 4 = (5 / 4) * A * r₀ := by
    rw [hBal]
    field_simp [hr₀.ne']
    ring
  let P := fun r : ℝ => A * r + B / r ^ 4
  let U := max 1 (P r₀ + 1)
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left ..)
  let lo := min 1 (4 / (U * (2 + 4 * k ^ 2)))
  let hi := 4 * U
  have hLo : 0 < lo := lt_min zero_lt_one (by positivity)
  have hHi : 0 < hi := by dsimp [hi]; positivity
  obtain ⟨M, hMpos, hM⟩ := transverse_moment_factor_bounded k hLo hHi
  refine ⟨M / (5 + Real.sqrt 41), by positivity, ?_⟩
  intro u x y value hMin
  let m₀ : ℝ × ℝ × ℝ := (1 / (1 + k ^ 2), k / (1 + k ^ 2), k ^ 2 / (1 + k ^ 2))
  have hMomentZero (r : ℝ) : weakAnchorCorrectionMoments (r, 0, m₀) = P r := by
    rw [weak_anchor_correction_moments_zero]
    dsimp [m₀, P, A, B]
    ring
  let x₀ := Real.sqrt (1 / (1 + k ^ 2))
  let y₀ := k * x₀
  have hx₀ : x₀ ^ 2 = 1 / (1 + k ^ 2) := Real.sq_sqrt (by positivity)
  have hxy₀ : x₀ * y₀ = k / (1 + k ^ 2) := by
    calc
      _ = k * x₀ ^ 2 := by dsimp [y₀]; ring
      _ = _ := by rw [hx₀, mul_one_div]
  have hy₀ : y₀ ^ 2 = k ^ 2 / (1 + k ^ 2) := by dsimp [y₀]; rw [mul_pow, hx₀, mul_one_div]
  have hUnit₀ : x₀ ^ 2 + y₀ ^ 2 = 1 := by rw [hx₀, hy₀,← add_div]; exact div_self (by positivity)
  have hOuter₀ : outerEdgeRayleigh 1 x₀ y₀ = lam := by
    have hEq := weak_anchor_outer_boundary_excess x₀ y₀
    dsimp only at hEq
    unfold outerEdgeRayleigh outerQuadratic
    norm_num
    rw [show 6 * y₀ ^ 2 + 4 * y₀ * (y₀ - x₀) + 2 * (y₀ - x₀) ^ 2 = 2 * x₀ ^ 2 - 8 * x₀
      * y₀ + 12 * y₀ ^ 2 by ring,
      hEq, hUnit₀]
    simp [y₀, k, lam]
  let f := 𝓝[>] (0 : ℝ)
  have hsLimit : Tendsto (id : ℝ → ℝ) f (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsPos : ∀ᶠ s : ℝ in f, 0 < s := self_mem_nhdsWithin
  have hFixed : ∀ᶠ s : ℝ in f, r₀ * s ∈ Set.Ioo 0 1 := by
    filter_upwards [hsPos, (hsLimit.const_mul r₀).eventually_lt_const (by simp : r₀
      * 0 < 1)] with s hs hsmall
    exact ⟨mul_pos hr₀ hs, hsmall⟩
  let upperError := fun s : ℝ => weakAnchorCorrectionMoments (r₀, s, m₀) - P r₀
  have hUpperError : Tendsto upperError f (𝓝 0) := by
    have hNear := weak_anchor_uniform_correction hr₀ hr₀
      (eventually_const.mpr (show r₀ ∈ Set.Icc r₀ r₀ by simp)) hsLimit
      (hsPos.mono fun s hs => hs.le) (show Tendsto (fun _ : ℝ => m₀) f
        (𝓝 m₀) from tendsto_const_nhds)
    simpa only [upperError, hMomentZero, id_eq] using hNear
  have hTrial : ∀ᶠ s : ℝ in f, (value s - lam) / s ≤ P r₀ + upperError s := by
    filter_upwards [hMin, hsPos, hFixed] with s hmin hs hFixed
    have hBound := hmin.2.2.2 (r₀ * s) hFixed x₀ y₀ hUnit₀
    have hExact := weak_anchor_correction_eq (x := x₀) (y := y₀) hr₀.ne' hs.ne'
      (sub_ne_zero.mpr (ne_of_gt hFixed.2))
    unfold weakAnchorEdge at hBound
    rw [hExact, hOuter₀, weak_anchor_correction_moments, hx₀, hxy₀, hy₀] at hBound
    apply (div_le_iff₀ hs).mpr
    dsimp [upperError, m₀, P] at *
    nlinarith only [hBound]
  have hF : ∀ᶠ s : ℝ in f, value s ≤ lam + U * s := by
    filter_upwards [hTrial, hsPos, hUpperError.eventually_lt_const zero_lt_one] with s htrial hs he
    have hB := (div_le_iff₀ hs).mp (htrial.trans (show P r₀ + upperError s ≤ U by
      exact (add_le_add_right he.le _).trans (le_max_right ..)))
    linarith only [hB]
  let r := fun s : ℝ => u s / s
  have hFloor : ∀ᶠ s : ℝ in f, lam + u s / 4 + (5 + Real.sqrt 41) * (y s - k * x s) ^ 2 +
      4 * (x s) ^ 2 * s ^ 5 / (u s) ^ 4 ≤ value s := by
    filter_upwards [hMin, hsPos] with s hmin hs
    rw [hmin.2.2.1]
    exact weak_anchor_edge_floor hmin.1 hs hmin.2.1
  have hR : ∀ᶠ s : ℝ in f, r s ∈ Set.Icc lo hi := by
    have hSmall : ∀ᶠ s : ℝ in f, U * s < 1 :=
      (hsLimit.const_mul U).eventually_lt_const (by simp)
    filter_upwards [hMin, hsPos, hFloor, hF, hSmall] with s hm hs hf hb hsmall
    obtain ⟨hup, hdown⟩ := weak_anchor_ratio_localization hs hm.1.1 hU hsmall.le hm.2.1 hf hb
    refine ⟨?_, hup⟩
    by_cases hOne : r s ≤ 1
    · have hPos : 0 ≤ r s := (div_pos hm.1.1 hs).le
      have hPow : (r s) ^ 4 ≤ r s := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hPos hOne (n := 3)) hPos
      exact (min_le_right ..).trans (hdown.trans hPow)
    · exact (min_le_left ..).trans (le_of_not_ge hOne)
  have hGapSq : Tendsto (fun s => (y s - k * x s) ^ 2) f (𝓝 0) := by
    have hUpper : ∀ᶠ s : ℝ in f, (y s - k * x s) ^ 2 ≤ U * s / (5 + Real.sqrt 41) := by
      filter_upwards [hMin, hsPos, hFloor, hF] with s hm hs hfloor hbound
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hfloor, hbound, hm.1.1, show 0 ≤ 4 * (x s) ^ 2
        * s ^ 5 / (u s) ^ 4 by positivity]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hUpper
    simpa using (hsLimit.const_mul U).div_const (5 + Real.sqrt 41)
  have hGap : Tendsto (fun s => y s - k * x s) f (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hGapSq.sqrt
  obtain ⟨hX, hXY, hY⟩ := weak_anchor_direction_moments (hMin.mono fun _ hm => hm.2.1) hGap
  let mom := fun s : ℝ => ((x s) ^ 2, x s * y s, (y s) ^ 2)
  have hMom : Tendsto mom f (𝓝 m₀) := hX.prodMk_nhds (hXY.prodMk_nhds hY)
  let lowerError := fun s : ℝ => weakAnchorCorrectionMoments (r s, s, mom s) - P (r s)
  have hLowerError : Tendsto lowerError f (𝓝 0) := by
    simpa only [lowerError, hMomentZero, id_eq] using
      weak_anchor_uniform_correction hLo hHi hR hsLimit (hsPos.mono fun _ h => h.le) hMom
  let directionExcess := fun s : ℝ => (5 + Real.sqrt 41) * (y s - k * x s) ^ 2 / s
  have hExact : ∀ᶠ s : ℝ in f,
      (value s - lam) / s = P (r s) + lowerError s + directionExcess s := by
    filter_upwards [hMin, hsPos, hR] with s hm hs hr
    have hEq := weak_anchor_correction_eq (x := x s) (y := y s) (hLo.trans_le hr.1).ne' hs.ne'
      (show 1 - r s * s ≠ 0 by dsimp [r]; rw [div_mul_cancel₀ _ hs.ne']; exact
        (sub_pos.mpr hm.1.2).ne')
    have hDepth : r s * s = u s := div_mul_cancel₀ _ hs.ne'
    rw [hDepth] at hEq
    have hBoundary : outerEdgeRayleigh 1 (x s) (y s) =
        lam + (5 + Real.sqrt 41) * (y s - k * x s) ^ 2 := by
      have hE := weak_anchor_outer_boundary_excess (x s) (y s)
      dsimp only at hE
      unfold outerEdgeRayleigh outerQuadratic
      norm_num
      rw [show 6 * (y s) ^ 2 + 4 * y s * (y s - x s) + 2 * (y s - x s) ^ 2 = 2 * (x s) ^ 2 - 8
        * x s * y s + 12 * (y s) ^ 2 by ring,
        hE, hm.2.1, mul_one]
    rw [hm.2.2.1]
    unfold weakAnchorEdge
    rw [hEq, hBoundary, weak_anchor_correction_moments]
    change (lam + _ + s * weakAnchorCorrectionMoments (r s, s, mom s) - lam) / s = _
    dsimp only [directionExcess, lowerError]
    field_simp [hs.ne']
    ring
  have hNonneg : ∀ᶠ s : ℝ in f, 0 ≤ directionExcess s := by
    filter_upwards [hsPos] with s hs
    dsimp [directionExcess]
    positivity
  have hLower : ∀ᶠ s : ℝ in f, P (r s) + lowerError s ≤ (value s - lam) / s := by
    filter_upwards [hExact, hNonneg] with s he hn
    rw [he]
    exact le_add_of_nonneg_right hn
  have hDirectionRate : ∀ᶠ s : ℝ in f, |y s - k * x s| ≤ M / (5 + Real.sqrt 41) * s := by
    have hSmall := hsLimit.eventually_lt_const (show (0 : ℝ) < 1 / (2 * hi) by positivity)
    filter_upwards [hMin, hsPos, hR, hExact, hSmall] with s hm hs hr he hsmall
    have hDepth : r s * s = u s := div_mul_cancel₀ _ hs.ne'
    have hTrialDir := hm.2.2.2 (u s) hm.1 x₀ y₀ hUnit₀
    have hEq := weak_anchor_correction_eq (x := x₀) (y := y₀) (hLo.trans_le hr.1).ne' hs.ne'
      (by rw [hDepth]; exact (sub_pos.mpr hm.1.2).ne')
    rw [hDepth] at hEq
    unfold weakAnchorEdge at hTrialDir
    rw [hEq, hOuter₀, weak_anchor_correction_moments, hx₀, hxy₀, hy₀] at hTrialDir
    have hTrial : (value s - lam) / s ≤ weakAnchorCorrectionMoments (r s, s, m₀) := by
      apply (div_le_iff₀ hs).mpr
      dsimp only [m₀]
      linarith only [hTrialDir]
    let z := y s - k * x s
    let F := weakAnchorCorrectionMoments (r s, s, transverseMomentFactor k (x s) (y s))
    have hFactor : weakAnchorCorrectionMoments (r s, s, mom s) -
        weakAnchorCorrectionMoments (r s, s, m₀) = z * F :=
      correction_transverse_factor hm.2.1
    have hBound : |F| ≤ M := hM hr ⟨hs.le, hsmall.le⟩ hm.2.1
    have hEnergy : (5 + Real.sqrt 41) * z ^ 2 / s ≤ -(z * F) := by
      rw [he] at hTrial
      dsimp only [lowerError, directionExcess] at hTrial
      linarith only [hTrial, hFactor]
    have hMul : (5 + Real.sqrt 41) * |z| ^ 2 ≤ (M * s) * |z| := by
      rw [sq_abs]
      calc
        _ ≤ -(z * F) * s := (div_le_iff₀ hs).mp hEnergy
        _ ≤ |z * F| * s := mul_le_mul_of_nonneg_right (neg_le_abs _) hs.le
        _ ≤ (M * s) * |z| := by
          rw [abs_mul]
          calc
            _ ≤ (|z| * M) * s := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBound (abs_nonneg z)) hs.le
            _ = _ := by ring
    have hSlope : 0 < 5 + Real.sqrt 41 := by positivity
    change |z| ≤ M / (5 + Real.sqrt 41) * s
    by_cases hz : |z| = 0
    · rw [hz]
      positivity
    have hPos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm hz)
    have hCancel : (5 + Real.sqrt 41) * |z| ≤ M * s := by
      apply (mul_le_mul_iff_right₀ hPos).mp
      nlinarith only [hMul]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hSlope).mpr (by simpa only [mul_comm] using hCancel)
  rw [← hCoeff]
  have hProfile := weak_anchor_profile_value_and_point hA hr₀ hBal
    (hR.mono fun _ h => ⟨hLo.trans_le h.1, h.2⟩) hLowerError hUpperError hLower hTrial
  exact ⟨hProfile.1, hProfile.2, hDirectionRate⟩

private theorem weakAnchorEdge_matches_hessian {γ u s : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (d : ℝ × ℝ) :
    lineHessian (limitingCost (γ * s ^ 5) 0 γ) (u, 1) d = γ * weakAnchorEdge u s d.1 d.2 := by
  have hz : (u, 1) ∈ depthTriangle (1 : ℝ) := ⟨hu.1, hu.2, le_rfl⟩
  have hDomain := mem_rationalDomain (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hz
  have hSplit : normalizeCost (γ * s ^ 5) 0 γ 0 = fun w =>
      normalizeCost (γ * s ^ 5) 0 0 0 w + γ * normalizeCost 0 0 1 0 w := by
    funext w
    simp [normalizeCost]
  have hOuterScale : lineHessian (fun w => γ * normalizeCost 0 0 1 0 w) (u, 1) d =
      γ * lineHessian (normalizeCost 0 0 1 0) (u, 1) d :=
    iteratedDeriv_const_mul_field γ _
  rw [limitingHessian_eq hz, hSplit, lineHessian_add (normalizeCost_slice_smoothAt hDomain)
    (contDiffAt_const.mul (normalizeCost_slice_smoothAt (α := 0) (β := 0) (γ := 1) hDomain)),
    hOuterScale, ← limitingHessian_eq hz, ← limitingHessian_eq hz, limitingAnchor_scale,
    anchorHessian_formula hu.1 zero_lt_one, outerHessian_at_gap zero_lt_one hu.2]
  simp only [weakAnchorEdge, anchorEdgeRayleigh, anchorRayleigh, outerEdgeRayleigh, outerQuadratic,
    one_pow, inv_one, one_mul, div_one, one_div]
  ring

private theorem fifthRoot_tendsto :
    Tendsto (fun x : ℝ => x ^ ((5 : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h := (Real.continuousAt_rpow_const 0 ((5 : ℝ)⁻¹) (.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by norm_num : ((5 : ℝ)⁻¹) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    exact Real.rpow_pos_of_pos hx _

private theorem limitingCurvature_weakAnchor_asymptotic {γ : ℝ} (hγ : 0 < γ) :
    let scale := fun ε : ℝ => ε ^ ((5 : ℝ)⁻¹)
    let k := (Real.sqrt 41 - 5) / 4
    let A := (6 - 20 * k + 20 * k ^ 2) / (1 + k ^ 2)
    let B := 6 / (1 + k ^ 2)
    let r₀ := (4 * B / A) ^ ((5 : ℝ)⁻¹)
    ∃ C > 0, ∀ (L : ℝ → ℝ) (points : ℝ → (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ α > 0, IsLeast
        ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections) (L α)) →
      (∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
        lineHessian (limitingCost (γ * ε) 0 γ) (points ε).1 (points ε).2 = L (γ * ε)) →
      Tendsto (fun ε => (L (γ * ε) / γ - (7 - Real.sqrt 41)) / scale ε)
        (𝓝[>] 0) (𝓝 ((5 / 4) * A * r₀)) ∧
      Tendsto (fun ε => (points ε).1.1 / scale ε) (𝓝[>] 0) (𝓝 r₀) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, |(points ε).2.2 - k * (points ε).2.1| ≤ C * scale ε) := by
  intro scale k A B r₀
  obtain ⟨C, hCpos, hC⟩ := weak_anchor_edge_asymptotic
  refine ⟨C, hCpos, ?_⟩
  intro L points hLeast hPoints
  have hPow : Tendsto (fun s : ℝ => s ^ 5) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := ((continuous_id : Continuous (fun s : ℝ => s)).pow 5).continuousAt (x := 0)
      have hPower : Tendsto (fun s : ℝ => s ^ (5 : ℕ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (5 : ℕ))) := h
      rw [zero_pow (by decide : (5 : ℕ) ≠ 0)] at hPower
      exact hPower.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
      exact pow_pos (mem_Ioi.mp hs) 5
  let q := fun s : ℝ => points (s ^ 5)
  have hMin : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (q s).1.1 ∈ Ioo 0 1 ∧ (q s).2.1 ^ 2 + (q s).2.2 ^ 2 = 1 ∧
      L (γ * s ^ 5) / γ = weakAnchorEdge (q s).1.1 s (q s).2.1 (q s).2.2 ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → L (γ * s ^ 5) / γ
        ≤ weakAnchorEdge v s a b := by
    filter_upwards [hPow.eventually hPoints, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hp hs
    obtain ⟨hEdge, hValue⟩ := hp
    change q s ∈ capEdgeUnitDirections at hEdge
    change lineHessian (limitingCost (γ * s ^ 5) 0 γ) (q s).1 (q s).2 = L (γ * s ^ 5) at hValue
    have hCoordinates : ((q s).1.1, 1) = (q s).1 := Prod.ext rfl hEdge.2.symm
    have hDepth : (q s).1.1 ∈ Ioo (0 : ℝ) 1 := ⟨hEdge.1.1.1, hEdge.1.1.2.1.trans_eq hEdge.2⟩
    refine ⟨hDepth, hEdge.1.2, ?_, ?_⟩
    · rw [← hCoordinates, weakAnchorEdge_matches_hessian hDepth] at hValue
      rw [← hValue, mul_div_cancel_left₀ _ hγ.ne']
    · intro v hv a b hab
      have hTrial : ((v, 1), (a, b)) ∈ capEdgeUnitDirections := ⟨⟨⟨hv.1, hv.2, le_rfl⟩, hab⟩, rfl⟩
      have hBound := (hLeast _ (mul_pos hγ (pow_pos hs 5))).2 ⟨_, hTrial, rfl⟩
      change L (γ * s ^ 5) ≤ lineHessian (limitingCost (γ * s ^ 5) 0 γ) (v, 1) (a, b) at hBound
      rw [weakAnchorEdge_matches_hessian hv] at hBound
      exact (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using hBound)
  have hAsymptotic := hC hMin
  have hPower {ε : ℝ} (hε : ε ∈ Ioi (0 : ℝ)) : (scale ε) ^ 5 = ε :=
    Real.rpow_inv_natCast_pow (mem_Ioi.mp hε).le (by decide : (5 : ℕ) ≠ 0)
  refine ⟨(hAsymptotic.1.comp fifthRoot_tendsto).congr' ?_,
    (hAsymptotic.2.1.comp fifthRoot_tendsto).congr' ?_,
    ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change (L (γ * (scale ε) ^ 5) / γ - (7 - Real.sqrt 41)) / scale ε = _
    rw [hPower hε]
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change (points ((scale ε) ^ 5)).1.1 / scale ε = _
    rw [hPower hε]
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      fifthRoot_tendsto.eventually hAsymptotic.2.2] with ε hε hRate
    change |(points ((scale ε) ^ 5)).2.2 - k * (points ((scale ε) ^ 5)).2.1| ≤
      C * scale ε at hRate
    rwa [hPower hε] at hRate

/-- The limiting curvature and all minimizing depths have exact fifth-root laws
when the anchor weight approaches zero relative to a fixed positive outer weight. -/
theorem weak_anchor_curvature_limit :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost input.1 0 input.2.1 input.2.2
    ∀ {γ : ℝ}, 0 < γ →
    let scale := fun ε : ℝ => ε ^ ((5 : ℝ)⁻¹)
    let k := (Real.sqrt 41 - 5) / 4
    let A := (6 - 20 * k + 20 * k ^ 2) / (1 + k ^ 2)
    let B := 6 / (1 + k ^ 2)
    let r₀ := (4 * B / A) ^ ((5 : ℝ)⁻¹)
    ∃ (C : ℝ) (_ : 0 < C) (L : ℝ → ℝ),
      (∀ α > 0, 0 < L α ∧
        IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections)
          (L α) ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
          L α < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
        Tendsto (fun c => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
          (fun z => readCost (α, γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))})
          (𝓝[>] 0) (𝓝 (L α))) ∧
      Tendsto (fun ε => (L (γ * ε) / γ - (7 - Real.sqrt 41)) / scale ε) (𝓝[>] 0) (𝓝 ((5 / 4)
        * A * r₀)) ∧
      ∀ points : ℝ → (ℝ × ℝ) × (ℝ × ℝ),
        (∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ cappedUnitDirections ∧
          lineHessian (limitingCost (γ * ε) 0 γ) (points ε).1 (points ε).2 = L (γ * ε)) →
        Tendsto (fun ε => (points ε).1.1 / scale ε) (𝓝[>] 0) (𝓝 r₀) ∧
        (∀ᶠ ε : ℝ in 𝓝[>] 0, |(points ε).2.2 - k * (points ε).2.1| ≤ C * scale ε) := by
  intro readCost γ hγ scale k A B r₀
  have hFixed (α : ℝ) (hα : 0 < α) : ∃ value > 0,
      IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections) value ∧
      (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
        value < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
      Tendsto (fun c => c ^ 5 * optimalPhysicalModulus α 0 γ c) (𝓝[>] 0) (𝓝 value) := by
    obtain ⟨coeff, hCoeff, _, _⟩ := weak_outer_curvature_limit hα
    exact ⟨coeff γ, hCoeff γ hγ⟩
  let L := fun α => if hα : 0 < α then (hFixed α hα).choose else 0
  have hLocal (α : ℝ) (hα : 0 < α) : 0 < L α ∧
      IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections) (L α) ∧
      (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
        L α < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
      Tendsto (fun c => c ^ 5 * optimalPhysicalModulus α 0 γ c) (𝓝[>] 0) (𝓝 (L α)) := by
    simpa only [L, dite_eq_left hα] using (hFixed α hα).choose_spec
  have hLeast (α : ℝ) (hα : 0 < α) := (hLocal α hα).2.1
  obtain ⟨C, hCpos, hAsymptotic⟩ := limitingCurvature_weakAnchor_asymptotic hγ
  refine ⟨C, hCpos, L, hLocal, ?_, ?_⟩
  · have hExists (ε : ℝ) (hε : 0 < ε) : ∃ p ∈ capEdgeUnitDirections,
        lineHessian (limitingCost (γ * ε) 0 γ) p.1 p.2 = L (γ * ε) :=
      (hLeast _ (mul_pos hγ hε)).1
    let points : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun ε =>
      if hε : 0 < ε then (hExists ε hε).choose else ((0, 0), (0, 0))
    have hPoints : ∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
        lineHessian (limitingCost (γ * ε) 0 γ) (points ε).1 (points ε).2 = L (γ * ε) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
      simpa only [points, dite_eq_left (mem_Ioi.mp hε)]
        using (hExists ε (mem_Ioi.mp hε)).choose_spec
    exact (hAsymptotic L points hLeast hPoints).1
  · intro points hPoints
    have hEdge : ∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
        lineHessian (limitingCost (γ * ε) 0 γ) (points ε).1 (points ε).2 = L (γ * ε) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hPoints] with ε hε hp
      have hNot : ¬ (points ε).1.2 < 1 := by
        intro hlt
        exact ((hLocal (γ * ε) (mul_pos hγ (mem_Ioi.mp hε))).2.2.1 _ hp.1 hlt).ne' hp.2
      exact ⟨⟨hp.1, hp.1.1.2.2.eq_of_not_lt hNot⟩, hp.2⟩
    exact (hAsymptotic L points hLeast hEdge).2

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit
