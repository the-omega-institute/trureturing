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
      |n - 1/2 * log (1+2*r)| ≤ sqrt 2 + sqrt π ∧
      (m = 0 → n = 0) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)) ∧
        |n / sqrt (r*θ) - 1 - r * thinCoefficient θ| ≤ 4*r^2) := by
  have he : MeasurableSet J ∧ Ioo 0 m ⊆ J ∧ J ⊆ Ioi 0 := by
    rcases hJ with ⟨L,hL,rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨measurableSet_Ioo, fun _ x => ⟨x.1,x.2.trans_le hL⟩, fun _ x => x.1⟩
    · exact ⟨measurableSet_Ioi, fun _ x => x.1, Subset.rfl⟩
  obtain ⟨hK,hT,hlo,hhi⟩ := cauchy_corner_rectangle_comparison a m J ha hm he.1 he.2.1 he.2.2
  refine ⟨hK,hT,?_⟩
  dsimp only
  constructor
  · rw [← mul_div_assoc]
    apply abs_le.mpr
    constructor
    · exact (by linarith only [sqrt_nonneg π] :
        -(sqrt 2 + sqrt π) ≤ -sqrt 2).trans hlo
    · refine hhi.trans (add_le_add_right ?_ _)
      have hs : sqrt (m/(a+m)) ≤ 1 := by
        apply sqrt_le_one.mpr
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (sqrt_nonneg π)
  constructor
  · intro hzero
    have hzeroK : tailKernel a m J = 0 := by
      subst m
      funext p
      simp [tailKernel]
    have hzeroOp : integralKernelOp vol _ hK = 0 := by
      ext1 f
      apply Lp.ext
      filter_upwards [integralKernelOp_ae vol _ hK f, Lp.coeFn_zero ℂ 2 vol] with x hx h0
      change (integralKernelOp vol _ hK f : ℝ → ℂ) x = (0 : Lp ℂ 2 vol) x
      rw [hx,h0]
      simp [hzeroK]
    exact (traceNorm_transport hzeroOp hT).trans (by rw [traceNorm_zero])
  intro hr hrh
  let r := m/a
  let J₁ := (fun u : ℝ => a*u) ⁻¹' J
  have hnorm : (∃ s : ℝ, r ≤ s ∧ J₁ = Ioo 0 s ∧ θ = arctan s) ∨
      (J₁ = Ioi 0 ∧ θ = π/2) := by
    rcases hJ with ⟨L,hL,rfl,hθ⟩ | ⟨rfl,hθ⟩
    · exact Or.inl ⟨L/a,div_le_div_of_nonneg_right hL ha.le,ioo_preimage_dilation ha,hθ⟩
    · exact Or.inr ⟨ioi_preimage_dilation ha,hθ⟩
  obtain ⟨hK',hT',hL',hS',hEq⟩ := corner_traceNorm_dilation ha hm he.1 he.2.2
  obtain ⟨hL,hS,_,hLead⟩ := cauchy_corner_thin_leading r J₁ θ hr.le
    (hrh.trans_lt (by norm_num)) hnorm
  obtain ⟨hL₂,hS₂,hThin⟩ := cauchy_corner_thin_correction r J₁ θ hr hrh hnorm
  change traceNorm (integralKernelOp vol _ hK) hT = traceNorm (integralKernelOp vol _ hL) hS at hEq
  rw [hEq]
  exact ⟨hLead hr,hThin⟩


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
      |n - 1/2 * log (1+2*r)| ≤ sqrt 2 + sqrt π ∧
      (m = 0 → n = 0) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)) ∧
        |n / sqrt (r*θ) - 1 - r * thinCoefficient θ| ≤ 4*r^2) := by
  rcases hsides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ordered_corner_trace_bounds ha hm hJ
  · rw [swapped_cornerKernel]
    obtain ⟨hK,hT,hbounds⟩ := ordered_corner_trace_bounds ha hm hJ
    obtain ⟨hKt,hTt,hEq⟩ := integralKernelOp_transpose_traceNorm vol hK hT
    refine ⟨hKt,hTt,?_⟩
    dsimp only
    rw [hEq]
    exact hbounds


private theorem thinCoefficient_moment_formula {θ D : ℝ} {Z : ℂ}
    (hθ : 0 < θ) (hθπ : θ ≤ π/2)
    (hRe : Z.re = -sin θ ^ 2 / 2)
    (hD : D = (θ + sin θ * cos θ) / 2)
    (hIm : Z.im = D) :
    (1/2 : ℝ) * (Z.re / θ + (1 / sqrt 3) * sqrt (D/θ - ‖Z‖^2/θ^2)) =
      (-sin θ ^ 2 + sqrt ((θ ^ 2 - sin θ ^ 2) / 3)) / (4 * θ) := by
  have hdisc : θ * D - ‖Z‖ ^ 2 = (θ ^ 2 - sin θ ^ 2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hRe, hIm, hD]
    linear_combination -(sin θ ^ 2 / 4) * sin_sq_add_cos_sq θ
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
    cornerMomentCoefficient J = thinCoefficient θ ∧ cornerMomentCoefficient J ≤ -θ/60 := by
  have hθπ : θ ≤ π/2 := by
    rcases hJ with ⟨s, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact (arctan_lt_pi_div_two s).le
    · rfl
  obtain ⟨hB,hD,hRe,hIm⟩ := cauchy_thin_book_moments hJ
  have hcoef : cornerMomentCoefficient J = thinCoefficient θ := by
    unfold cornerMomentCoefficient thinCoefficient
    dsimp only at hB hD hRe hIm ⊢
    rw [hB]
    exact thinCoefficient_moment_formula hθ hθπ hRe hD hIm
  refine ⟨hcoef, ?_⟩
  rw [hcoef]
  have hbound := (cauchy_corner_thin_coefficient_bounds θ hθ hθπ).1
  have hneg : thinCoefficient θ =
      -((sin θ ^ 2 - sqrt ((θ ^ 2 - sin θ ^ 2) / 3)) / (4 * θ)) := by
    unfold thinCoefficient
    rw [← neg_div]
    congr 1
    ring
  rw [hneg]
  linarith only [hbound]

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
      let n := traceNorm (integralKernelOp vol _ hK) hT
      let r := m/a
      let J₁ := (fun u : ℝ => a*u) ⁻¹' J
      |n - 1/2 * log (1+2*r)| ≤ sqrt 2 + sqrt π ∧
      (m = 0 → n = 0) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)) ∧
        |n / sqrt (r*θ) - 1 - r * cornerMomentCoefficient J₁| ≤ 4*r^2 ∧
        (∫ y in J₁, ‖(denom 1 0 y)⁻¹‖ ^ 2) = θ ∧
        cornerMomentCoefficient J₁ ≤ -θ/60 ∧
        (r ≤ θ/480 → θ*r/120 ≤ |n / sqrt (r*θ) - 1|)) := by
  obtain ⟨hK,hT,hlog,hzero,hthin⟩ := unequal_corner_trace_bounds ha hm hJ hsides
  refine ⟨hK,hT,hlog,hzero,?_⟩
  intro hr hrh
  let r := m/a
  let J₁ := (fun u : ℝ => a*u) ⁻¹' J
  have hθJ₁ : 0 < θ ∧ ((∃ s : ℝ, 0 ≤ s ∧ J₁ = Ioo 0 s ∧ θ = arctan s) ∨
      (J₁ = Ioi 0 ∧ θ = π / 2)) := by
    rcases hJ with ⟨L,hL,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hs : r ≤ L/a := div_le_div_of_nonneg_right hL ha.le
      refine ⟨arctan_pos.mpr (hr.trans_le hs), Or.inl ⟨L/a, (hr.trans_le hs).le, ?_, rfl⟩⟩
      ext u
      change (0 < a*u ∧ a*u < L) ↔ (0 < u ∧ u < L/a)
      rw [mul_pos_iff_of_pos_left ha, lt_div_iff₀ ha, mul_comm a u]
    · refine ⟨by positivity, Or.inr ⟨?_, rfl⟩⟩
      ext u
      exact mul_pos_iff_of_pos_left ha
  obtain ⟨hEq,hcoef⟩ := cornerMomentCoefficient_eq_and_le hθJ₁.1 hθJ₁.2
  obtain ⟨hLead,hSecond⟩ := hthin hr hrh
  rw [← hEq] at hSecond
  have hB := (cauchy_thin_book_moments hθJ₁.2).1
  refine ⟨hLead,hSecond,hB,hcoef,?_⟩
  intro hsmall
  have h1 := (abs_le.mp hSecond).2
  have h2 := mul_le_mul_of_nonneg_left hcoef hr.le
  have h3 := mul_le_mul_of_nonneg_left hsmall hr.le
  change θ * r / 120 ≤ _
  calc
    θ * r / 120 ≤ -(traceNorm (integralKernelOp vol _ hK) hT / sqrt (r*θ) - 1) := by
      linarith only [h1,h2,h3]
    _ ≤ _ := neg_le_abs _


end
end D5.S3.Analytic.Fourier.CauchyUnequalCorner
