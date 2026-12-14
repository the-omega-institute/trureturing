/- GID: D5/S3/Analytic/Fourier/CauchyUnequalCorner
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical unequal-side Cauchy corner estimate with its exact first relative correction. -/

import D5.S3.Analytic.Fourier.CauchyCornerRectangle
import D5.S3.Analytic.Fourier.CauchyCornerThinSign
import D5.S3.MeasureTheory.RealAffineRepresentation
import D5.S3.Quantum.Analysis.TraceClass.IntegralKernelTranspose

/-!
Omega original.

The physical Cauchy corner has a uniform logarithmic estimate and a
first-order thin-side expansion in either orientation. The coefficient
uses the three moments of the normalized kernel and is strictly negative
at every fixed positive longer side.
-/

open Filter MeasureTheory Real Set NullConeGravity TraceClass
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerTrace (denom)
open D5.S3.Analytic.Fourier.CauchyCornerRectangle
open D5.S3.Analytic.Fourier.CauchyCornerThin
open D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
open D5.S3.Analytic.Fourier.CauchyCornerThinSign
open D5.S3.Quantum.Analysis.TraceClass (isometricSandwich isometricSandwich_traceNorm)
open D5.S3.Quantum.Analysis.TraceClass.IntegralKernelTranspose (integralKernelOp_transpose_traceNorm)

namespace D5.S3.Analytic.Fourier.CauchyUnequalCorner
noncomputable section

private abbrev vol : Measure ℝ := volume
private abbrev Line := Lp ℂ 2 vol

open Omega.RealAffine (affineUnitary dilation scale)

private def positiveDilation {a : ℝ} (_ha : 0 < a) : Line ≃ₗᵢ[ℂ] Line :=
  affineUnitary 1 (dilation 1 (Real.log a⁻¹))

private theorem positiveDilation_ae {a : ℝ} (ha : 0 < a) (f : Line) :
    (positiveDilation ha f : ℝ → ℂ) =ᵐ[vol] (fun x => (Real.sqrt a : ℂ) * f (a*x)) := by
  have hs : scale (dilation 1 (Real.log a⁻¹)) = a⁻¹ := by
    rw [show scale (dilation 1 (Real.log a⁻¹)) = Real.exp (1 * Real.log a⁻¹) from rfl,
      one_mul, Real.exp_log (inv_pos.mpr ha)]
  filter_upwards [Omega.RealAffine.affineUnitary_ae (dilation 1 (Real.log a⁻¹)) f] with x hx
  change (affineUnitary 1 (dilation 1 (Real.log a⁻¹)) f : ℝ → ℂ) x = _
  rw [hx, hs, show (dilation 1 (Real.log a⁻¹)).a = 0 from rfl, add_zero,
    Real.sqrt_inv, inv_inv, div_inv_eq_mul, mul_comm x a]

private theorem quasiMeasurePreserving_dilation {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun x : ℝ => a*x) vol vol := by
  refine ⟨measurable_const_mul a, ?_⟩
  rw [Real.map_volume_mul_left ha.ne']
  exact (Measure.AbsolutelyContinuous.rfl : vol ≪ vol).smul_left
    (c := ENNReal.ofReal |a⁻¹|)

private theorem tailKernel_dilation {a m : ℝ} (ha : 0 < a) (J : Set ℝ) (x y : ℝ) :
    tailKernel 1 (m / a) ((fun u : ℝ => a * u) ⁻¹' J) (x,y) =
      (a : ℂ) * tailKernel a m J (a*x,a*y) := by
  have hex : (x,y) ∈ Ioo 0 (m / a) ×ˢ ((fun u : ℝ => a*u) ⁻¹' J) ↔
      (a*x,a*y) ∈ Ioo 0 m ×ˢ J := by
    change (0 < x ∧ x < m / a) ∧ a*y ∈ J ↔ (0 < a*x ∧ a*x < m) ∧ a*y ∈ J
    rw [mul_pos_iff_of_pos_left ha, lt_div_iff₀ ha, mul_comm a x]
  unfold tailKernel
  by_cases h : (x,y) ∈ Ioo 0 (m / a) ×ˢ ((fun u : ℝ => a*u) ⁻¹' J)
  · rw [indicator_of_mem h, indicator_of_mem (hex.mp h)]
    have hden : denom a (a*x) (a*y) = (a : ℂ) * denom 1 x y := by
      unfold denom
      push_cast
      ring
    rw [hden, mul_inv_rev]
    have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
    calc
      _ = ((a : ℂ) * (a : ℂ)⁻¹) * (denom 1 x y)⁻¹ := by rw [mul_inv_cancel₀ ha', one_mul]
      _ = _ := by ring
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hex.mpr h), mul_zero]

private theorem dilation_intertwines {a m : ℝ} (ha : 0 < a) {J : Set ℝ}
    (hK : MemLp (tailKernel a m J) 2 (vol.prod vol))
    (hL : MemLp (tailKernel 1 (m/a) ((fun u : ℝ => a*u) ⁻¹' J)) 2 (vol.prod vol))
    (f : Line) :
    positiveDilation ha (integralKernelOp vol _ hK f) =
      integralKernelOp vol _ hL (positiveDilation ha f) := by
  apply Lp.ext
  have hKae := (quasiMeasurePreserving_dilation ha).ae (integralKernelOp_ae vol _ hK f)
  filter_upwards [positiveDilation_ae ha (integralKernelOp vol _ hK f), hKae,
    integralKernelOp_ae vol _ hL (positiveDilation ha f)] with x hx hk hLx
  change (positiveDilation ha (integralKernelOp vol _ hK f) : ℝ → ℂ) x =
    (integralKernelOp vol _ hL (positiveDilation ha f) : ℝ → ℂ) x
  rw [hx, hk, hLx, ← integral_const_mul]
  let g (y : ℝ) := tailKernel a m J (a*x,y) * f y
  have hsub : (∫ y, (a : ℂ) * g (a*y)) = ∫ y, g y := by
    simp_rw [← Complex.real_smul]
    rw [integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha),
      smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  change (∫ y, (Real.sqrt a : ℂ) * g y) = _
  rw [integral_const_mul, ← hsub, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [positiveDilation_ae ha f] with y hy
  rw [tailKernel_dilation ha J, hy]
  unfold g
  ring

/-- Unitarily remove a positive regularizer from the exact zero-extended Cauchy corner. -/
private theorem corner_traceNorm_dilation {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    {J : Set ℝ} (hJ : MeasurableSet J) (hpos : J ⊆ Ioi (0 : ℝ)) :
    let J₁ := (fun u : ℝ => a*u) ⁻¹' J
    ∃ (hK : MemLp (tailKernel a m J) 2 (vol.prod vol))
      (hT : IsTraceClass (integralKernelOp vol _ hK))
      (hL : MemLp (tailKernel 1 (m/a) J₁) 2 (vol.prod vol))
      (hS : IsTraceClass (integralKernelOp vol _ hL)),
      traceNorm (integralKernelOp vol _ hK) hT = traceNorm (integralKernelOp vol _ hL) hS := by
  let J₁ := (fun u : ℝ => a*u) ⁻¹' J
  have hJ₁ : MeasurableSet J₁ := hJ.preimage (measurable_const_mul a)
  have hpos₁ : J₁ ⊆ Ioi (0 : ℝ) := by
    intro x hx
    have h := hpos hx
    change 0 < x
    exact (mul_pos_iff_of_pos_left ha).mp h
  obtain ⟨hK,hT,_⟩ := cauchy_corner_tail_trace a m 0 J ha hm le_rfl hJ hpos
  obtain ⟨hL,hS,_⟩ := cauchy_corner_tail_trace 1 (m/a) 0 J₁ one_pos
    (div_nonneg hm ha.le) le_rfl hJ₁ hpos₁
  let U := positiveDilation ha
  let T := integralKernelOp vol _ hK
  let S := integralKernelOp vol _ hL
  have hSand : isometricSandwich U.toLinearIsometry T = S := by
    ext1 x
    have h := dilation_intertwines ha hK hL (U.symm x)
    change U (T (U.symm x)) = S (U (U.symm x)) at h
    rw [U.apply_symm_apply] at h
    let V := U.toLinearIsometry.toContinuousLinearMap
    change U (T (V.adjoint x)) = S x
    rw [show V.adjoint = U.symm.toLinearIsometry.toContinuousLinearMap from U.adjoint_eq_symm]
    exact h
  refine ⟨hK,hT,hL,hS,?_⟩
  obtain ⟨h',h⟩ := isometricSandwich_traceNorm U.toLinearIsometry T hT
  exact (traceNorm_transport hSand h').symm.trans h |>.symm


private theorem ioo_preimage_dilation {a L : ℝ} (ha : 0 < a) :
    (fun u : ℝ => a*u) ⁻¹' Ioo 0 L = Ioo 0 (L / a) := by
  ext x
  change (0 < a*x ∧ a*x < L) ↔ 0 < x ∧ x < L/a
  rw [mul_pos_iff_of_pos_left ha, lt_div_iff₀ ha, mul_comm a x]

private theorem ioi_preimage_dilation {a : ℝ} (ha : 0 < a) :
    (fun u : ℝ => a*u) ⁻¹' Ioi 0 = Ioi 0 := by
  ext x
  exact mul_pos_iff_of_pos_left ha

private def thinCoefficient (θ : ℝ) : ℝ :=
  (-sin θ ^ 2 + sqrt ((θ ^ 2 - sin θ ^ 2) / 3)) / (4 * θ)

/-- The finite and half-line longer-side estimates for a physical corner with the shorter output side. -/
private theorem ordered_corner_trace_bounds {a m θ : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    {J : Set ℝ}
    (hJ : (∃ L : ℝ, m ≤ L ∧ J = Ioo 0 L ∧ θ = arctan (L/a)) ∨
      (J = Ioi 0 ∧ θ = π / 2)) :
    ∃ (hK : MemLp (tailKernel a m J) 2 (vol.prod vol))
      (hT : IsTraceClass (integralKernelOp vol _ hK)),
      let n := traceNorm (integralKernelOp vol _ hK) hT
      let r := m / a
      (0 ≤ n - 1/2 * log (1+2*r) ∧
        (0 < r → 0 < n - 1/2 * log (1+2*r)) ∧
        n - 1/2 * log (1+2*r) ≤
          sqrt 2 * (1 - exp (-2) / 2) + sqrt π * sqrt (m/(a+m))) ∧
      (r < 1 → |n - sqrt (r*θ)| ≤ sqrt (r*θ) * r / (sqrt 3 * (1-r)) ∧
        (0 < r → |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)))) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1 - r * thinCoefficient θ| ≤ 4*r^2) := by
  have he : MeasurableSet J ∧ Ioo 0 m ⊆ J ∧ J ⊆ Ioi 0 := by
    rcases hJ with ⟨L,hL,rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨measurableSet_Ioo, fun _ x => ⟨x.1,x.2.trans_le hL⟩, fun _ x => x.1⟩
    · exact ⟨measurableSet_Ioi, fun _ x => x.1, Subset.rfl⟩
  let r := m/a
  let J₁ := (fun u : ℝ => a*u) ⁻¹' J
  have hnorm : (∃ s : ℝ, r ≤ s ∧ J₁ = Ioo 0 s ∧ θ = arctan s) ∨
      (J₁ = Ioi 0 ∧ θ = π/2) := by
    rcases hJ with ⟨L,hL,rfl,hθ⟩ | ⟨rfl,hθ⟩
    · exact Or.inl ⟨L/a,div_le_div_of_nonneg_right hL ha.le,ioo_preimage_dilation ha,hθ⟩
    · exact Or.inr ⟨ioi_preimage_dilation ha,hθ⟩
  obtain ⟨hK,hT,hL,hS,hEq⟩ := corner_traceNorm_dilation ha hm he.1 he.2.2
  refine ⟨hK,hT,?_⟩
  dsimp only
  rw [hEq]
  have hJ₁ : MeasurableSet J₁ := he.1.preimage (measurable_const_mul a)
  have hshort : Ioo 0 r ⊆ J₁ := by
    rw [← ioo_preimage_dilation ha]
    exact preimage_mono he.2.1
  have hpos : J₁ ⊆ Ioi 0 := by
    rw [← ioi_preimage_dilation ha]
    exact preimage_mono he.2.2
  have htailRatio : (m/a) / (1 + m/a) = m / (a + m) := by
    have hden : 0 < a + m := add_pos_of_pos_of_nonneg ha hm
    have hden' : 0 < 1 + r := add_pos_of_pos_of_nonneg one_pos (div_nonneg hm ha.le)
    field_simp [ha.ne', hden.ne', hden'.ne']
  have hlog := cauchy_corner_unit_rectangle_centered_bounds (div_nonneg hm ha.le) hJ₁ hshort hpos hL hS
  refine ⟨?_, ?_⟩
  · dsimp only at hlog
    rw [htailRatio] at hlog
    exact hlog
  constructor
  · intro hr
    obtain ⟨_,_,hAbs,hRel⟩ := cauchy_corner_thin_leading r J₁ θ
      (div_nonneg hm ha.le) hr hnorm
    exact ⟨hAbs,hRel⟩
  · intro hr hrh
    obtain ⟨_,_,hThin⟩ := cauchy_corner_thin_correction r J₁ θ hr hrh hnorm
    exact hThin


/-- The exact rectangular Cauchy kernel supported on the designated output and input sets. -/
def rectangularCornerKernel (a : ℝ) (output input : Set ℝ) (p : ℝ × ℝ) : ℂ :=
  (output ×ˢ input).indicator (fun q => (denom a q.1 q.2)⁻¹) p

private theorem swapped_cornerKernel (a m : ℝ) (J : Set ℝ) :
    rectangularCornerKernel a J (Ioo 0 m) = tailKernel a m J ∘ Prod.swap := by
  funext p
  rcases p with ⟨x,y⟩
  have hsym : denom a x y = denom a y x := by simp [denom, add_comm]
  by_cases hx : x ∈ J <;> by_cases hy : y ∈ Ioo 0 m <;>
    simp [rectangularCornerKernel, tailKernel, hx, hy, hsym]

/-- The estimates apply in either ordering of the physical corner's two sides. -/
private theorem unequal_corner_trace_bounds {a m θ : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    {J output input : Set ℝ}
    (hJ : (∃ L : ℝ, m ≤ L ∧ J = Ioo 0 L ∧ θ = arctan (L/a)) ∨
      (J = Ioi 0 ∧ θ = π / 2))
    (hsides : (output = Ioo 0 m ∧ input = J) ∨ (output = J ∧ input = Ioo 0 m)) :
    ∃ (hK : MemLp (rectangularCornerKernel a output input) 2 (vol.prod vol))
      (hT : IsTraceClass (integralKernelOp vol _ hK)),
      let n := traceNorm (integralKernelOp vol _ hK) hT
      let r := m/a
      (0 ≤ n - 1/2 * log (1+2*r) ∧
        (0 < r → 0 < n - 1/2 * log (1+2*r)) ∧
        n - 1/2 * log (1+2*r) ≤
          sqrt 2 * (1 - exp (-2) / 2) + sqrt π * sqrt (m/(a+m))) ∧
      (r < 1 → |n - sqrt (r*θ)| ≤ sqrt (r*θ) * r / (sqrt 3 * (1-r)) ∧
        (0 < r → |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)))) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1 - r * thinCoefficient θ| ≤ 4*r^2) := by
  rcases hsides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ordered_corner_trace_bounds ha hm hJ
  · rw [swapped_cornerKernel]
    obtain ⟨hK,hT,hbounds⟩ := ordered_corner_trace_bounds ha hm hJ
    obtain ⟨hKt,_,traceClassEquiv,normEq⟩ := integralKernelOp_transpose_traceNorm vol hK
    have hTt := traceClassEquiv.mpr hT
    refine ⟨hKt,hTt,?_⟩
    dsimp only
    rw [normEq hT hTt]
    exact hbounds


private theorem thinCoefficient_moment_formula {θ D : ℝ} {Z : ℂ}
    (hθ : 0 < θ) (hθπ : θ ≤ π/2)
    (hRe : Z.re = -sin θ ^ 2 / 2)
    (hdisc : θ * D - ‖Z‖ ^ 2 = (θ ^ 2 - sin θ ^ 2) / 4) :
    (1/2 : ℝ) * (Z.re / θ + (1 / sqrt 3) * sqrt (D/θ - ‖Z‖^2/θ^2)) =
      (-sin θ ^ 2 + sqrt ((θ ^ 2 - sin θ ^ 2) / 3)) / (4 * θ) := by
  have hδ : 0 ≤ θ ^ 2 - sin θ ^ 2 := by
    have hsin : 0 ≤ sin θ :=
      sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [pi_pos])
    exact sub_nonneg.mpr (pow_le_pow_left₀ hsin (sin_lt hθ).le 2)
  have hr : D / θ - ‖Z‖ ^ 2 / θ ^ 2 =
      ((θ ^ 2 - sin θ ^ 2) / 3) * (sqrt 3 / (2 * θ)) ^ 2 := by
    have hs : sqrt 3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
    field_simp [hθ.ne']
    nlinarith only [hdisc, hs]
  rw [hr, sqrt_mul (div_nonneg hδ (by norm_num)), sqrt_sq (by positivity), hRe]
  have hs : sqrt (3 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs,hθ.ne']
  ring

/-- The first relative correction expressed using the moments of the normalized kernel. -/
def cornerMomentCoefficient (J : Set ℝ) : ℝ :=
  let q (y : ℝ) := (denom 1 0 y)⁻¹
  let p (y : ℝ) := Complex.I * q y ^ 2
  let B := ∫ y in J, ‖q y‖ ^ 2
  let D := ∫ y in J, ‖p y‖ ^ 2
  let Z := ∫ y in J, star (q y) * p y
  (1/2) * (Z.re/B + (1/sqrt 3) * sqrt (D/B - ‖Z‖^2/B^2))

/-- For every positive longer side, the moment coefficient equals the trigonometric
form and is at most minus one sixtieth of its angle. -/
private theorem cornerMomentCoefficient_eq_and_le {J : Set ℝ} {θ : ℝ}
    (hθ : 0 < θ)
    (hJ : (∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = arctan s) ∨
      (J = Ioi 0 ∧ θ = π / 2)) :
    cornerMomentCoefficient J = thinCoefficient θ ∧
      -θ/4 ≤ cornerMomentCoefficient J ∧ cornerMomentCoefficient J ≤ -θ/60 := by
  have hθπ : θ ≤ π/2 := by
    rcases hJ with ⟨s, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact (arctan_lt_pi_div_two s).le
    · rfl
  obtain ⟨hB,_,hRe,_,hdisc,_,_,_⟩ := cauchy_thin_book_moments hJ
  have hcoef : cornerMomentCoefficient J = thinCoefficient θ := by
    unfold cornerMomentCoefficient thinCoefficient
    dsimp only at hB hRe hdisc ⊢
    rw [hB] at hdisc ⊢
    exact thinCoefficient_moment_formula hθ hθπ hRe hdisc
  refine ⟨hcoef, ?_⟩
  rw [hcoef]
  obtain ⟨hmin,hmax⟩ := cauchy_corner_thin_coefficient_bounds θ hθ hθπ
  have hneg : thinCoefficient θ =
      -((sin θ ^ 2 - sqrt ((θ ^ 2 - sin θ ^ 2) / 3)) / (4 * θ)) := by
    unfold thinCoefficient
    rw [← neg_div]
    congr 1
    ring
  rw [hneg]
  constructor <;> linarith only [hmin,hmax]

/-- The rectangular physical corner is trace class. The logarithmic and first-order
bounds hold in either orientation, with a uniform quadratic remainder. At a fixed
positive longer side the relative leading error has a positive linear lower bound. -/
theorem unequal_corner_trace_moment_bounds {a m θ : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    {J output input : Set ℝ}
    (hJ : (∃ L : ℝ, m ≤ L ∧ J = Ioo 0 L ∧ θ = arctan (L/a)) ∨
      (J = Ioi 0 ∧ θ = π / 2))
    (hsides : (output = Ioo 0 m ∧ input = J) ∨ (output = J ∧ input = Ioo 0 m)) :
    ∃ (hK : MemLp (rectangularCornerKernel a output input) 2 (vol.prod vol))
      (hT : IsTraceClass (integralKernelOp vol _ hK)),
      let T := integralKernelOp vol _ hK
      let n := traceNorm T hT
      let r := m/a
      let J₁ := (fun u : ℝ => a*u) ⁻¹' J
      (0 ≤ n - 1/2 * log (1+2*r) ∧
        (0 < r → 0 < n - 1/2 * log (1+2*r)) ∧
        n - 1/2 * log (1+2*r) ≤
          sqrt 2 * (1 - exp (-2) / 2) + sqrt π * sqrt (m/(a+m))) ∧
      (m = 0 → T = 0 ∧ n = 0) ∧
      (r < 1 → |n - sqrt (r*θ)| ≤ sqrt (r*θ) * r / (sqrt 3 * (1-r)) ∧
        (0 < r → |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)))) ∧
      (∫ y in J₁, ‖(denom 1 0 y)⁻¹‖ ^ 2) = θ ∧
      (0 < θ → -θ/4 ≤ cornerMomentCoefficient J₁ ∧
        cornerMomentCoefficient J₁ ≤ -θ/60) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1 - r * cornerMomentCoefficient J₁| ≤ 4*r^2) ∧
      (0 < r → r ≤ θ/480 → θ*r/120 ≤ 1 - n / sqrt (r*θ)) := by
  obtain ⟨hK,hT,hlog,hleading,hthin⟩ := unequal_corner_trace_bounds ha hm hJ hsides
  refine ⟨hK,hT,hlog,?_,hleading,?_⟩
  · intro hm0
    have hzeroK : rectangularCornerKernel a output input = 0 := by
      rcases hsides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        funext p <;> simp [rectangularCornerKernel, hm0]
    have hzeroOp : integralKernelOp vol _ hK = 0 := by
      ext1 f
      apply Lp.ext
      filter_upwards [integralKernelOp_ae vol _ hK f, Lp.coeFn_zero ℂ 2 vol] with x hx h0
      change (integralKernelOp vol _ hK f : ℝ → ℂ) x = (0 : Lp ℂ 2 vol) x
      rw [hx,h0]
      simp [hzeroK]
    exact ⟨hzeroOp, (traceNorm_transport hzeroOp hT).trans (by rw [traceNorm_zero])⟩
  let r := m/a
  let J₁ := (fun u : ℝ => a*u) ⁻¹' J
  have hJ₁ : (∃ s : ℝ, 0 ≤ s ∧ J₁ = Ioo 0 s ∧ θ = arctan s) ∨
      (J₁ = Ioi 0 ∧ θ = π / 2) := by
    rcases hJ with ⟨L,hL,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨L/a,div_nonneg (hm.trans hL) ha.le,ioo_preimage_dilation ha,rfl⟩
    · exact Or.inr ⟨ioi_preimage_dilation ha,rfl⟩
  have hθ (hr : 0 < r) : 0 < θ := by
    rcases hJ with ⟨L,hL,_,rfl⟩ | ⟨_,rfl⟩
    · exact arctan_pos.mpr (hr.trans_le (div_le_div_of_nonneg_right hL ha.le))
    · positivity
  have hθπ : θ ≤ π/2 := by
    rcases hJ₁ with ⟨s,_,_,rfl⟩ | ⟨_,rfl⟩
    · exact (arctan_lt_pi_div_two s).le
    · rfl
  refine ⟨(cauchy_thin_book_moments hJ₁).1,?_,?_,?_⟩
  · intro hpos
    exact (cornerMomentCoefficient_eq_and_le hpos hJ₁).2
  · intro hr hrh
    have hcoef := (cornerMomentCoefficient_eq_and_le (hθ hr) hJ₁).1
    rw [hcoef]
    exact hthin hr hrh
  · intro hr hsmall
    have hhalf : r ≤ 1/2 := by
      have hπ := Real.pi_lt_four
      linarith only [hsmall,hθπ,hπ]
    obtain ⟨hEq,_,hcoefMax⟩ := cornerMomentCoefficient_eq_and_le (hθ hr) hJ₁
    have hSecond := hthin hr hhalf
    rw [← hEq] at hSecond
    have h1 := (abs_le.mp hSecond).2
    have h2 := mul_le_mul_of_nonneg_left hcoefMax hr.le
    have h3 := mul_le_mul_of_nonneg_left hsmall hr.le
    change θ * r / 120 ≤ _
    linarith only [h1,h2,h3]


end
end D5.S3.Analytic.Fourier.CauchyUnequalCorner
