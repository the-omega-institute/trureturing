/- GID: D5/S3/Quantum/Semigroups/WuColdTransverseBase
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuColdTransverseBase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform weighted transverse deficit Hessian lower bound at the cold Gibbs base. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.Matrix.Positivity
import D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation
import D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The transverse base estimate for Wu arXiv:2610.33686v1 (3.54), at exponent
three with one tracial spectator. In cold-first order the diagonal base is
`diag(t,t,1,1)`. The quadratic coefficient is half the line's second derivative. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuColdTransverseBase

open D5.S3.Quantum.Semigroups
open WuCubicOperatorBridge (Mat Occupation)
open WuUniformGibbsWeightedCubic
open WuRepeatedMiddleCubic (alpha)
open WuCubicThermalBasis (e)
open D5.S3.Quantum.FiniteDimensional (qubitZ)
open WuTwoTemperatureCubicPhysicalBridge (G GInv generator)
open WuTwoTemperatureCubicDeficit (operatorEntropy operatorDeficit)
open private gamma from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic
open private sandwich_transported cold_energy_expansion spectator_energy_expansion from
  D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
open private traceTerm sqrt_pow_even cubicForm_add cubicForm_smul from
  D5.S3.Quantum.Semigroups.WuWeightedCubicForms
open D5.S3.Quantum.Subentropy.UniformIntegrals (inverse_power)

open private scalar_log_kernel_integrable scalar_log_resolvent_integral from
  D5.S3.Divergence.AudenaertBinaryHolevoBound
open private realResolventScalar coldScalar_realResolventScalar from
  D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
open private alpha_nonneg_le_quarter from D5.S3.Quantum.Semigroups.WuClosedResolventCycles
open private traceRe traceRe_apply cubicFirst cubicSecond wordTwo secondMatrix spectralTrace
  integralSecond integrate_first_second hasDerivAt_affine hasDerivAt_cubic
  hasDerivAt_cubicFirst from D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation

private def r (x u : ℝ) : ℝ := (x + u)⁻¹

private theorem integral_r_sq {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => r x u ^ 2) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), r x u ^ 2) = x⁻¹ := by
  simpa [r, inv_pow, add_comm, one_div] using inverse_power x hx 0

private theorem integral_r_cube {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => r x u ^ 3) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), r x u ^ 3) = (2 * x ^ 2)⁻¹ := by
  simpa [r, inv_pow, add_comm, one_div, show (1 + 1 : ℝ) = 2 by norm_num] using
    inverse_power x hx 1

/-- Half the second derivative of the cubic trace-log resolvent, counting an
unordered off-diagonal pair once. The combined kernel retains tail cancellation. -/
def pairKernel (x y u : ℝ) : ℝ :=
  3 * (3 * (x + y) * r 1 u - 2 + u ^ 3 * (r x u ^ 2 * r y u + r y u ^ 2 * r x u))

private def slopeKernel (x u : ℝ) : ℝ :=
  (9 * x ^ 2) * (r 1 u - r x u) + (3 * x ^ 3) * r x u ^ 2

private def slope (x : ℝ) : ℝ := 9 * x ^ 2 * Real.log x + 3 * x ^ 2

private theorem integral_slopeKernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (slopeKernel x) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), slopeKernel x u) = slope x := by
  have hi : IntegrableOn (fun u => 9 * x ^ 2 * (r 1 u - r x u)) (Ioi 0) :=
    (scalar_log_kernel_integrable x hx).const_mul _
  obtain ⟨hj, hjval⟩ := integral_r_sq hx
  refine ⟨hi.add (hj.const_mul _), ?_⟩
  unfold slopeKernel slope
  rw [integral_add hi (hj.const_mul _), integral_const_mul, integral_const_mul,
    hjval]
  change 9 * x ^ 2 * (∫ u in Ioi (0 : ℝ), (1 + u)⁻¹ - (x + u)⁻¹) +
    3 * x ^ 3 * x⁻¹ = _
  rw [scalar_log_resolvent_integral x hx]
  field_simp [hx.ne'] <;> ring

/-- The actual three-resolvent pair kernel integrates to the divided difference
of the derivative of `3 * x ^ 3 * Real.log x`. -/
theorem integral_pairKernel_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    IntegrableOn (pairKernel x y) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), pairKernel x y u) = (slope x - slope y) / (x - y) := by
  have heq (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      (slopeKernel x u - slopeKernel y u) / (x - y) = pairKernel x y u := by
    have hu' : 0 < u := mem_Ioi.mp hu
    unfold slopeKernel pairKernel r
    field_simp [sub_ne_zero.mpr hxy, (add_pos hx hu').ne', (add_pos hy hu').ne',
      (add_pos zero_lt_one hu').ne'] <;> ring
  obtain ⟨hxi, hxv⟩ := integral_slopeKernel hx
  obtain ⟨hyi, hyv⟩ := integral_slopeKernel hy
  refine ⟨IntegrableOn.congr_fun ((hxi.sub hyi).div_const _) heq measurableSet_Ioi, ?_⟩
  calc
    _ = ∫ u in Ioi (0 : ℝ), (slopeKernel x u - slopeKernel y u) / (x - y) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => (heq u hu).symm
    _ = _ := by
      simp only [div_eq_mul_inv, integral_mul_const, integral_sub hxi hyi, hxv, hyv]

theorem integral_pairKernel_same {x : ℝ} (hx : 0 < x) :
    IntegrableOn (pairKernel x x) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), pairKernel x x u) = 18 * x * Real.log x + 15 * x := by
  have heq (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      (18 * x) * (r 1 u - r x u) + (18 * x ^ 2) * r x u ^ 2 -
        (6 * x ^ 3) * r x u ^ 3 = pairKernel x x u := by
    unfold pairKernel r
    have hu' : 0 < u := mem_Ioi.mp hu
    field_simp [(add_pos hx hu').ne', (add_pos zero_lt_one hu').ne'] <;> ring
  have h₁ : IntegrableOn (fun u => 18 * x * (r 1 u - r x u)) (Ioi 0) :=
    (scalar_log_kernel_integrable x hx).const_mul _
  obtain ⟨h₂, h₂val⟩ := integral_r_sq hx
  obtain ⟨h₃, h₃val⟩ := integral_r_cube hx
  refine ⟨IntegrableOn.congr_fun
    ((h₁.add (h₂.const_mul _)).sub (h₃.const_mul _)) heq measurableSet_Ioi, ?_⟩
  calc
    _ = ∫ u in Ioi (0 : ℝ), (18 * x) * (r 1 u - r x u) + (18 * x ^ 2) * r x u ^ 2 -
          (6 * x ^ 3) * r x u ^ 3 :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => (heq u hu).symm
    _ = _ := by
      have hsep := integral_sub (h₁.add (h₂.const_mul (18 * x ^ 2)))
        (h₃.const_mul (6 * x ^ 3))
      simp only [Pi.add_apply, Pi.sub_apply] at hsep
      rw [hsep, integral_add h₁ (h₂.const_mul (18 * x ^ 2)), integral_const_mul,
        integral_const_mul, integral_const_mul, h₂val, h₃val]
      change 18 * x * (∫ u in Ioi (0 : ℝ), (1 + u)⁻¹ - (x + u)⁻¹) +
        18 * x ^ 2 * x⁻¹ - 6 * x ^ 3 * (2 * x ^ 2)⁻¹ = _
      rw [scalar_log_resolvent_integral x hx]
      field_simp [hx.ne'] <;> ring

/-- The Gibbs field and mass logarithm subtract this pair coefficient.
The diagonal coefficients of the root cube are (2x+y) and (2y+x). -/
def entropyPair (x y : ℝ) : ℝ :=
  (∫ u in Ioi (0 : ℝ), pairKernel x y u) -
    (3 * (x + y) + 3 * ((2 * x + y) * Real.log x + (2 * y + x) * Real.log y))

theorem entropyPair_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    entropyPair x y =
      3 * (x ^ 2 + x * y + y ^ 2) * (Real.log x - Real.log y) / (x - y) := by
  rw [entropyPair, (integral_pairKernel_of_ne hx hy hxy).2]
  unfold slope
  field_simp [sub_ne_zero.mpr hxy] <;> ring

theorem entropyPair_same {x : ℝ} (hx : 0 < x) : entropyPair x x = 9 * x := by
  rw [entropyPair, (integral_pairKernel_same hx).2]
  ring

/-- At the two physical root levels the logarithm cancels Wu's denominator. -/
theorem alpha_mul_entropyPair_cross {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    alpha (1 / t) * entropyPair t 1 = (9 / 4 : ℝ) * (1 + t) := by
  let R : ℝ := 1 / t
  have hR : 1 < R := (lt_div_iff₀ ht).2 (by simpa using ht1)
  have hlogR := Real.log_pos hR
  have hlogt : Real.log t = -Real.log R := by simp [R, one_div, Real.log_inv]
  have hden : 0 < R ^ 2 + R + 1 := by positivity
  change alpha R * entropyPair t 1 = _
  rw [entropyPair_of_ne ht zero_lt_one ht1.ne, hlogt, Real.log_one, sub_zero,
    alpha, if_neg hR.ne.symm]
  field_simp [hlogR.ne', hden.ne', sub_ne_zero.mpr ht1.ne]
  dsimp [R]
  field_simp [ht.ne'] <;> ring

/-- The factors of the relative root act on the actual diagonal base. -/
def level (t : ℝ) (i : Occupation) : ℝ := if i.2 = 0 then t else 1

theorem base_eq {t : ℝ} (ht : 0 ≤ t) :
    M t (1 : Mat) = diagonal (fun i : Occupation => (level t i : ℂ)) := by
  rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i.2 = 0
  · simp only [scaleEntry, level, hi, if_true]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  · simp [scaleEntry, level, hi]

theorem base_resolvent {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    WuRealResolventDifferentiation.resolvent (M t (1 : Mat)) u =
      diagonal (fun i : Occupation => (r (level t i) u : ℂ)) := by
  have h : (u : ℂ) • (1 : Mat) = u • (1 : Mat) := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [WuRealResolventDifferentiation.resolvent, add_comm, ← h,
    ← coldScalar_realResolventScalar ht hu]
  simp only [WuClosedResolventCycles.coldScalar, realResolventScalar, level, r, add_comm]

/-- This is the second derivative supplied by dominated differentiation of the
actual cubic trace logarithm. A local floor around the point suffices. -/
private theorem hasDerivAt_cubicTrace_deriv {n : ℕ}
    (A Z : Matrix (Fin n) (Fin n) ℂ) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ A + b • Z) :
    HasDerivAt (deriv fun b : ℝ => spectralTrace (A + b • Z))
      (3 * ∫ u in Ioi (0 : ℝ), (secondMatrix A Z u).trace.re) 0 := by
  obtain ⟨U, hU, hOpen, h0⟩ := mem_nhds_iff.mp hfloor
  have hd := (integrate_first_second A Z 0 c hc hfloor).2
  simp only [zero_smul, add_zero, integralSecond] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hOpen.mem_nhds h0] with b hb
  exact (integrate_first_second A Z b c hc
    (Filter.mem_of_superset (hOpen.mem_nhds hb) hU)).1.deriv

private def orderedKernel (x y u : ℝ) : ℝ :=
  (2 * x + y) * r 1 u - 1 + u ^ 3 * r x u ^ 2 * r y u

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem resolvent_diagonal (x : ι → ℝ) (u : ℝ)
    (hx : ∀ i, 0 < x i) (hu : 0 ≤ u) :
    WuRealResolventDifferentiation.resolvent (diagonal fun i => (x i : ℂ)) u =
      diagonal (fun i => (r (x i) u : ℂ)) := by
  have hshift : diagonal (fun i => (x i : ℂ)) + u • (1 : Matrix ι ι ℂ) =
      diagonal (fun i => ((x i + u : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Complex.real_smul, Matrix.smul_apply]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, Matrix.smul_apply]
  rw [WuRealResolventDifferentiation.resolvent, hshift]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  rw [r, Complex.ofReal_inv, mul_inv_cancel₀]
  exact_mod_cast (add_pos_of_pos_of_nonneg (hx i) hu).ne'

private theorem entry_mul_flip (Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (i j : ι) :
    Z i j * Z j i = ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hZ.apply j i]
  simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (Z i j)

private theorem entry_norm_flip (Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (i j : ι) :
    ‖Z j i‖ = ‖Z i j‖ := by
  rw [← hZ.apply j i, norm_star]

/-- The diagonal of the quadratic coefficient of the physical cubic mass. -/
theorem cubicSecond_diagonal (x : ι → ℝ) (Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (i : ι) :
    (cubicSecond (diagonal fun k => (x k : ℂ)) Z i i).re =
      ∑ j, (2 * x i + x j) * ‖Z i j‖ ^ 2 := by
  have h (z : ι → ℝ) :
      (Z * diagonal (fun k => (z k : ℂ)) * Z) i i =
        ∑ j, ((z j * ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, mul_comm (Z i j), mul_assoc, entry_mul_flip Z hZ,
      Complex.ofReal_mul]
  have hZZ : ((Z * Z) i i).re = ∑ j, ‖Z i j‖ ^ 2 := by
    simp only [Matrix.mul_apply, entry_mul_flip Z hZ, Complex.re_sum, Complex.ofReal_re]
  have hL : ((Z * (Z * diagonal (fun k => (x k : ℂ)))) i i).re =
      x i * ∑ j, ‖Z i j‖ ^ 2 := by
    rw [← Matrix.mul_assoc, Matrix.mul_diagonal, mul_comm ((Z * Z) i i),
      Complex.re_ofReal_mul, hZZ]
  have hR : ((diagonal (fun k => (x k : ℂ)) * (Z * Z)) i i).re =
      x i * ∑ j, ‖Z i j‖ ^ 2 := by
    rw [Matrix.diagonal_mul, Complex.re_ofReal_mul, hZZ]
  simp only [cubicSecond, Matrix.mul_assoc, Matrix.add_apply, Complex.add_re, hL, hR,
    Complex.re_sum, Complex.ofReal_re]
  rw [← Matrix.mul_assoc Z (diagonal _), h x, Complex.re_sum]
  simp only [Complex.ofReal_re]
  simp only [add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, two_mul] <;> ring

private theorem orderedKernel_diagonal (x : ι → ℝ) (Z : Matrix ι ι ℂ)
    (hZ : Z.IsHermitian) (hx : ∀ i, 0 < x i) {u : ℝ} (hu : 0 ≤ u) (i : ι) :
    (secondMatrix (diagonal fun k => (x k : ℂ)) Z u i i).re =
      2 * ∑ j, orderedKernel (x i) (x j) u * ‖Z i j‖ ^ 2 := by
  let d : ι → ℂ := fun j => (r (x j) u : ℂ)
  have hw : (wordTwo (diagonal d) Z i i).re =
      ∑ j, (r (x i) u ^ 2 * r (x j) u) * ‖Z i j‖ ^ 2 := by
    simp only [wordTwo, Matrix.mul_diagonal]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.sum_mul]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show d i * Z i j * d j * Z j i * d i =
        d i ^ 2 * d j * (Z i j * Z j i) by ring, entry_mul_flip Z hZ]
    simp only [d, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hZZ : ((Z * Z) i i).re = ∑ j, ‖Z i j‖ ^ 2 := by
    simp only [Matrix.mul_apply, entry_mul_flip Z hZ, Complex.re_sum, Complex.ofReal_re]
  have hs : (∑ j, orderedKernel (x i) (x j) u * ‖Z i j‖ ^ 2) =
      r 1 u * (∑ j, (2 * x i + x j) * ‖Z i j‖ ^ 2) - (∑ j, ‖Z i j‖ ^ 2) +
        u ^ 3 * (∑ j, (r (x i) u ^ 2 * r (x j) u) * ‖Z i j‖ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold orderedKernel
    ring
  rw [secondMatrix, resolvent_diagonal x u hx hu, hs]
  change (((1 + u)⁻¹ • ((2 : ℕ) • cubicSecond (diagonal fun k => (x k : ℂ)) Z) -
    (2 : ℕ) • (Z * Z) + u ^ 3 • ((2 : ℕ) • wordTwo (diagonal d) Z)) i i).re = _
  simp only [two_nsmul, Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.sub_re,
    Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
    cubicSecond_diagonal x Z hZ, hZZ, hw, r] <;> ring

theorem trace_secondMatrix_eq_pairKernel (x : ι → ℝ) (Z : Matrix ι ι ℂ)
    (hZ : Z.IsHermitian) (hx : ∀ i, 0 < x i) {u : ℝ} (hu : 0 ≤ u) :
    3 * (secondMatrix (diagonal fun i => (x i : ℂ)) Z u).trace.re =
      ∑ i, ∑ j, pairKernel (x i) (x j) u * ‖Z i j‖ ^ 2 := by
  let f (i j : ι) := orderedKernel (x i) (x j) u * ‖Z i j‖ ^ 2
  have hs : (∑ i, ∑ j, orderedKernel (x j) (x i) u * ‖Z i j‖ ^ 2) =
      ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [entry_norm_flip Z hZ i j] <;> rfl
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, orderedKernel_diagonal x Z hZ hx hu,
    ← Finset.mul_sum]
  change 3 * (2 * ∑ i, ∑ j, f i j) = _
  have hp (i j : ι) : pairKernel (x i) (x j) u * ‖Z i j‖ ^ 2 =
      3 * (f i j + orderedKernel (x j) (x i) u * ‖Z i j‖ ^ 2) := by
    dsimp [pairKernel, orderedKernel, f]
    ring
  simp only [hp, ← Finset.mul_sum, Finset.sum_add_distrib, hs] <;> ring

end Diagonal

/-- On an affine Hermitian line through a positive diagonal matrix, the actual
CFC trace Hessian is the sum of the integrated pair kernels over ordered entries. -/
theorem hasDerivAt_diagonal_trace_log {n : ℕ}
    (x : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsHermitian)
    (hx : ∀ i, 0 < x i) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Matrix (Fin n) (Fin n) ℂ) ≤
      diagonal (fun i => (x i : ℂ)) + b • Z) :
    HasDerivAt
      (deriv fun b : ℝ =>
        let A := diagonal (fun i => (x i : ℂ)) + b • Z
        ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace.re)
      (∑ i, ∑ j, (∫ u in Ioi (0 : ℝ), pairKernel (x i) (x j) u) * ‖Z i j‖ ^ 2) 0 := by
  have hd := hasDerivAt_cubicTrace_deriv (diagonal fun i => (x i : ℂ)) Z hc hfloor
  refine hd.congr_deriv ?_
  have hi (i j : Fin n) : IntegrableOn (pairKernel (x i) (x j)) (Ioi 0) := by
    by_cases h : x i = x j
    · rw [← h]
      exact (integral_pairKernel_same (hx i)).1
    · exact (integral_pairKernel_of_ne (hx i) (hx j) h).1
  have hj (i : Fin n) :
      IntegrableOn (fun u => ∑ j, pairKernel (x i) (x j) u * ‖Z i j‖ ^ 2) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => (hi i j).mul_const _
  rw [← integral_const_mul]
  calc
    _ = ∫ u in Ioi (0 : ℝ), ∑ i, ∑ j, pairKernel (x i) (x j) u * ‖Z i j‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu =>
        trace_secondMatrix_eq_pairKernel x Z hZ hx (mem_Ioi.mp hu).le
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hj i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
      simp only [integral_mul_const]

private def diagonalWeight (t : ℝ) (Y : Mat) : ℝ :=
  t ^ 3 * hsSq (block Y 0 0) + hsSq (block Y 1 1)

private def crossingWeight (t : ℝ) (Y : Mat) : ℝ := t * hsSq (block Y 0 1)

/-- The energy quadratic form from the two jumps in cold block coordinates.
The detailed-balance weight is (a_R=t^3/(1+t^3)). -/
def energyQuadratic (t : ℝ) (Y : Mat) : ℝ :=
  (9 / 4 : ℝ) * (diagonalWeight t Y +
    2 * (t ^ 3 / (1 + t ^ 3)) * hsSq (block Y 0 0 + block Y 1 1) +
    2 * (1 + t) * crossingWeight t Y)

/-- The energy term of the canonical operator deficit, evaluated on the relative root. -/
def relativeEnergy (t : ℝ) (X : Mat) : ℝ :=
  let R := 1 / t
  let N := M t X
  (9 / 8 : ℝ) *
    (N ^ 2 * (G R 1 * generator R 1 (GInv R 1 * N * GInv R 1) * G R 1)).trace.re

private theorem relativeEnergy_eq {t : ℝ} (ht : 0 < t) (X : Mat) :
    relativeEnergy t X =
      cubic t (gamma (1 / t)) (gamma (1 / t) * ((1 / t) ^ 3 - 1)) X := by
  unfold relativeEnergy
  dsimp only
  rw [sandwich_transported (1 / t) (one_div_pos.mpr ht), Matrix.mul_add,
    Matrix.trace_add, Complex.add_re, mul_add, cold_energy_expansion ht X,
    spectator_energy_expansion t X]
  unfold cubic cubicForm
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem energy_cubicQuadratic_eq {t : ℝ} (ht : 0 < t)
    {Y : Mat} (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    cubicQuadratic t (gamma (1 / t)) (gamma (1 / t) * ((1 / t) ^ 3 - 1)) 1 Y =
      energyQuadratic t Y := by
  have hz (p i j : Q) : Y (p, i) (p, j) = 0 := hP p i j
  have hflip (i j : Q) :
      Y (1, i) (0, j) = star (Y (0, j) (1, i)) :=
    (hY.apply (1, i) (0, j)).symm
  have h₀₁ : (0 : Q) ≠ 1 := by decide
  have h₁₀ : (1 : Q) ≠ 0 := by decide
  have hden : 1 + t ^ 3 ≠ 0 := by positivity
  have hs₂ : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hs₄ : Real.sqrt t ^ 4 = t ^ 2 := sqrt_pow_even ht.le 2
  have hs₆ : Real.sqrt t ^ 6 = t ^ 3 := sqrt_pow_even ht.le 3
  simp only [cubicQuadratic, quadratic, cubicForm, energyQuadratic, diagonalWeight, crossingWeight,
    massForm, coldMassForm, spectatorForm, spectatorAdjForm, coldForward, coldBackward, cycleForm,
    traceTerm, projWeight, lowVisit, hsSq, Fin.sum_univ_two, block_apply, Matrix.trace,
    Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    hz, hflip, h₀₁, h₁₀, if_true, if_false, one_mul, mul_one, zero_mul, mul_zero,
    add_zero, zero_add]
  norm_num [e, qubitZ, h₀₁, h₁₀, hs₂, hs₄, hs₆, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply,
    gamma, g₀] <;> field_simp [ht.ne', hden] <;> ring

/-- An exact centered quadratic identity for the physical energy in relative
normalization. The polynomial identity holds for every real line parameter. -/
theorem energy_centered {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) (b : ℝ) :
    relativeEnergy t (1 + b • Y) + relativeEnergy t (1 - b • Y) - 2 * relativeEnergy t 1 =
      b ^ 2 * (2 * energyQuadratic t Y) := by
  simp only [relativeEnergy_eq ht]
  rw [cubic_centered_difference, energy_cubicQuadratic_eq ht hY hP]

/-- The entropy pair sum counts both complex entries of the crossing block. -/
def entropyQuadratic (t : ℝ) (Y : Mat) : ℝ :=
  (entropyPair t t * t ^ 2 * hsSq (block Y 0 0) +
    entropyPair 1 1 * hsSq (block Y 1 1)) / 2 +
    entropyPair t 1 * crossingWeight t Y

private theorem entropyPair_comm (x y : ℝ) : entropyPair x y = entropyPair y x := by
  have h : pairKernel x y = pairKernel y x := by
    funext u
    unfold pairKernel
    ring
  unfold entropyPair
  rw [h]
  ring

/-- The corrected pair sum in physical coordinates, including the two
independent complex entries of a transverse crossing block. -/
theorem entropyQuadratic_eq_pairSum {t : ℝ} (ht : 0 < t) {Y : Mat} (hY : Y.IsHermitian) :
    entropyQuadratic t Y =
      (∑ i : Occupation, ∑ j : Occupation,
        entropyPair (level t i) (level t j) * ‖(M t Y) i j‖ ^ 2) / 2 := by
  have hscale (i : Occupation) : 0 ≤ scaleEntry t i.2 := by
    by_cases hi : i.2 = 0 <;> simp [scaleEntry, hi, Real.sqrt_nonneg]
  have hsq (i : Occupation) : scaleEntry t i.2 ^ 2 = level t i := by
    by_cases hi : i.2 = 0 <;> simp [scaleEntry, level, hi, Real.sq_sqrt ht.le]
  have hM (i j : Occupation) :
      ‖(M t Y) i j‖ ^ 2 = level t i * level t j * ‖Y i j‖ ^ 2 := by
    simp only [M, relativeRoot, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hscale i),
      abs_of_nonneg (hscale j), mul_pow, hsq]
    ring
  have hcross (p q : Q) : ‖Y (p, 1) (q, 0)‖ = ‖Y (q, 0) (p, 1)‖ :=
    entry_norm_flip Y hY (q, 0) (p, 1)
  simp only [entropyQuadratic, crossingWeight, hsSq, block_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, hM, hcross]
  norm_num [level, entropyPair_comm 1 t] <;> ring

private def gibbsField (t : ℝ) : Mat :=
  diagonal fun i => ((3 * Real.log (level t i) : ℝ) : ℂ)

/-- Entropy in the relative-root normalization. In particular the logarithm
of the mass uses the reciprocal of the base cubic mass, `highDensity t`. -/
theorem operatorEntropy_relative {t : ℝ} (ht : 0 < t) {N : Mat}
    (hN : IsStrictlyPositive N) :
    let T := (N ^ 3).trace.re
    operatorEntropy (1 / t) 1 N =
      ((3 : ℝ) • (N ^ 3 * CFC.log N)).trace.re -
        (N ^ 3 * gibbsField t).trace.re - T * Real.log (T * highDensity t) := by
  dsimp only
  let T := (N ^ 3).trace.re
  have hg : ((3 * Real.log t : ℝ) : ℂ) • coldProjection = gibbsField t := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.2 = 0 <;>
        simp [gibbsField, coldProjection, level, hi, Matrix.smul_apply, smul_eq_mul]
    · simp [gibbsField, coldProjection, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply]
  have hd : 0 < highDensity t := by unfold highDensity; positivity
  have hT : T * Real.log (T * highDensity t) =
      T * Real.log T + Real.log (highDensity t) * T := by
    by_cases h : T = 0
    · simp [h]
    · rw [Real.log_mul h hd.ne']
      ring
  have hlog : cfc Real.log (N ^ 3) = (3 : ℝ) • CFC.log N := by
    simpa only [CFC.log, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using
      CFC.log_pow' 3 N hN
  unfold operatorEntropy
  rw [hlog, cfc_log_gibbs ht, hg]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re,
    Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul]
  change _ = _ - _ - T * Real.log (T * highDensity t)
  rw [hT]
  ring

theorem entropyQuadratic_eq {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (Y : Mat) :
    alpha (1 / t) * entropyQuadratic t Y =
      (9 / 2 : ℝ) * alpha (1 / t) * diagonalWeight t Y +
      (9 / 4 : ℝ) * (1 + t) * crossingWeight t Y := by
  unfold entropyQuadratic diagonalWeight
  rw [entropyPair_same ht, entropyPair_same zero_lt_one]
  calc
    _ = (9 / 2 : ℝ) * alpha (1 / t) *
        (t ^ 3 * hsSq (block Y 0 0) + hsSq (block Y 1 1)) +
        (alpha (1 / t) * entropyPair t 1) * crossingWeight t Y := by ring
    _ = _ := by rw [alpha_mul_entropyPair_cross ht ht1]

theorem transverse_quadratic_lower_bound {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {Y : Mat} (hY : Y.IsHermitian) :
    (9 / 4 : ℝ) * weightedSq t Y ≤
      2 * (energyQuadratic t Y - alpha (1 / t) * entropyQuadratic t Y) := by
  have ht1 : t < 1 := by linarith
  have hα := (alpha_nonneg_le_quarter ht ht32).2
  have hn (A : Block) : 0 ≤ hsSq A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ diagonalWeight t Y :=
    add_nonneg (mul_nonneg (pow_nonneg ht.le _) (hn _)) (hn _)
  have hB : 0 ≤ crossingWeight t Y := mul_nonneg ht.le (hn _)
  have hA : 0 ≤ (t ^ 3 / (1 + t ^ 3)) * hsSq (block Y 0 0 + block Y 1 1) :=
    mul_nonneg (by positivity) (hn _)
  have hw : weightedSq t Y = diagonalWeight t Y + crossingWeight t Y := by
    rw [weightedSq_of_isHermitian t hY]
    unfold diagonalWeight crossingWeight
    ring
  rw [entropyQuadratic_eq ht ht1, energyQuadratic, hw]
  nlinarith only [hA, hB, mul_nonneg ht.le hB, mul_le_mul_of_nonneg_right hα hD]

private theorem sandwich_line (t : ℝ) (Y : Mat) (b : ℝ) :
    M t (1 + b • Y) = M t 1 + b • M t Y := by
  simp only [M, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem sandwich_hermitian (t : ℝ) {Y : Mat} (hY : Y.IsHermitian) :
    (M t Y).IsHermitian := by
  have hroot : (relativeRoot t).IsHermitian := by
    rw [Matrix.IsHermitian, relativeRoot, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (scaleEntry t i.2 : ℂ) = (scaleEntry t i.2 : ℂ)
    simp
  rw [Matrix.IsHermitian, M, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hroot.eq, hY.eq, mul_assoc]

private theorem level_pos {t : ℝ} (ht : 0 < t) (i : Occupation) : 0 < level t i := by
  unfold level
  split <;> positivity

-- The spectral floor argument from WuColdLogHessianBound, specialized to a line.
private theorem eventually_base_floor {t : ℝ} (ht : 0 < t) {Z : Mat}
    (hZ : Z.IsHermitian) (c : ℝ) (hc : 0 < c) (hlevel : ∀ i, 2 * c ≤ level t i) :
    ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Mat) ≤ M t 1 + b • Z := by
  have hbase : (2 * c) • (1 : Mat) ≤ M t 1 := by
    rw [Matrix.le_iff, base_eq ht.le, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (level t i : ℂ) - (2 * c : ℝ) • (1 : ℂ)
    rw [Complex.real_smul, mul_one, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hlevel i))
  have hcont : Continuous (fun b : ℝ => ‖b • Z‖) := by fun_prop
  have hn : ∀ᶠ b : ℝ in 𝓝 0, ‖b • Z‖ < c :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hc)
  filter_upwards [hn] with b hb
  have hs : (-c) • (1 : Mat) ≤ (-‖b • Z‖) • (1 : Mat) := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (-‖b • Z‖) • (1 : ℂ) - (-c) • (1 : ℂ)
    rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (neg_le_neg hb.le))
  have hpert : (-c) • (1 : Mat) ≤ b • Z := by
    apply hs.trans
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using
      IsSelfAdjoint.neg_algebraMap_norm_le_self (b • Z)
        (hZ.smul (IsSelfAdjoint.all b)).isSelfAdjoint
  simpa only [← add_smul, show 2 * c + -c = c by ring] using add_le_add hbase hpert

private abbrev occupationBasis : Occupation ≃ Fin 4 := finProdFinEquiv

private def E : Mat ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ occupationBasis

private theorem reindex_smul (a : ℝ) (A : Mat) : E (a • A) = a • E A := rfl

-- The CFC reindexing argument from WuColdLogHessianBound.verified.lean.
private theorem trace_cubic_log_reindex (A : Mat) (hA : A.IsHermitian) :
    ((3 : ℝ) • ((E A) ^ 3 * CFC.log (E A))).trace.re =
      ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace.re := by
  let F : Mat →⋆ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ := (StarAlgEquiv.ofAlgEquiv
    (Matrix.reindexAlgEquiv ℝ ℂ occupationBasis) (fun _ => rfl)).toStarAlgHom
  have hMap : F (CFC.log A) = CFC.log (F A) := by
    unfold CFC.log
    exact F.map_cfc Real.log A (A.finite_real_spectrum.continuousOn _)
      F.toLinearMap.continuous_of_finiteDimensional hA.isSelfAdjoint (hA.isSelfAdjoint.map F)
  change ((3 : ℝ) • ((F A) ^ 3 * CFC.log (F A))).trace.re = _
  rw [← hMap, ← map_pow, ← map_mul, ← map_smul]
  exact congrArg Complex.re (Matrix.trace_submatrix _ occupationBasis.symm)

private theorem base_trace_log_derivatives {t : ℝ} (ht : 0 < t) {Z : Mat}
    (hZ : Z.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Mat) ≤ M t 1 + b • Z) :
    let L := fun b : ℝ => let N := M t 1 + b • Z
      ((3 : ℝ) • (N ^ 3 * CFC.log N)).trace.re
    HasDerivAt (deriv L)
        (∑ i : Occupation, ∑ j : Occupation,
          (∫ u in Ioi (0 : ℝ), pairKernel (level t i) (level t j) u) * ‖Z i j‖ ^ 2) 0 ∧
      (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ L b) := by
  dsimp only
  let x : Fin 4 → ℝ := fun i => level t (occupationBasis.symm i)
  let D := diagonal (fun i => (x i : ℂ))
  have hD : E (M t 1) = D := by
    rw [base_eq ht.le]
    change (diagonal (fun i : Occupation => (level t i : ℂ))).submatrix
      occupationBasis.symm occupationBasis.symm = D
    exact Matrix.submatrix_diagonal_equiv _ _
  have hline (b : ℝ) : E (M t 1 + b • Z) = D + b • E Z := by
    rw [map_add, reindex_smul, hD]
  have hEZ : (E Z).IsHermitian := hZ.submatrix occupationBasis.symm
  have hfloor' : ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ≤ D + b • E Z := by
    filter_upwards [hfloor] with b hb
    have hOne : E (c • (1 : Mat)) = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [reindex_smul, map_one]
    rw [← hline, ← hOne, Matrix.le_iff, ← map_sub]
    exact (Matrix.posSemidef_submatrix_equiv occupationBasis.symm).2 (Matrix.le_iff.mp hb)
  have htrace : (fun b : ℝ => spectralTrace (D + b • E Z)) =
      fun b : ℝ => let N := M t 1 + b • Z
        ((3 : ℝ) • (N ^ 3 * CFC.log N)).trace.re := by
    funext b
    change ((3 : ℝ) • ((D + b • E Z) ^ 3 * CFC.log (D + b • E Z))).trace.re = _
    rw [← hline]
    exact trace_cubic_log_reindex _ ((sandwich_hermitian t Matrix.isHermitian_one).add
      (hZ.smul (IsSelfAdjoint.all b)))
  have hd := hasDerivAt_diagonal_trace_log x (E Z) hEZ
    (fun i => level_pos ht (occupationBasis.symm i)) hc hfloor'
  change HasDerivAt (deriv fun b : ℝ => spectralTrace (D + b • E Z)) _ 0 at hd
  rw [← htrace]
  refine ⟨hd.congr_deriv ?_, ?_⟩
  · let f (i j : Occupation) : ℝ :=
      (∫ u in Ioi (0 : ℝ), pairKernel (level t i) (level t j) u) * ‖Z i j‖ ^ 2
    change (∑ i : Fin 4, ∑ j : Fin 4, f (occupationBasis.symm i) (occupationBasis.symm j)) =
      ∑ i : Occupation, ∑ j : Occupation, f i j
    calc
      _ = ∑ i : Fin 4, ∑ j : Occupation, f (occupationBasis.symm i) j :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp occupationBasis.symm (f (occupationBasis.symm i))
      _ = _ := Equiv.sum_comp occupationBasis.symm (fun i => ∑ j : Occupation, f i j)
  · filter_upwards [hfloor'.eventually_nhds] with b hb
    exact (integrate_first_second D (E Z) b c hc hb).1.differentiableAt

private theorem hasDerivAt_cube_trace_mul (A Z W : Mat) (b : ℝ) :
    HasDerivAt (fun u : ℝ => ((A + u • Z) ^ 3 * W).trace.re)
      (cubicFirst (A + b • Z) Z * W).trace.re b := by
  simpa only [Function.comp_def, traceRe_apply] using
    (traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_cubic (hasDerivAt_affine A Z b)).mul_const W)

private theorem hasDerivAt_cube_trace_mul_first (A Z W : Mat) :
    HasDerivAt (fun b : ℝ => (cubicFirst (A + b • Z) Z * W).trace.re)
      (2 * (cubicSecond A Z * W).trace.re) 0 := by
  simpa only [Function.comp_def, traceRe_apply, zero_smul, add_zero, two_nsmul,
    add_mul, Matrix.trace_add, Complex.add_re, two_mul] using
    (traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_cubicFirst (hasDerivAt_affine A Z 0)).mul_const W)

private theorem base_mass {t : ℝ} (ht : 0 < t) :
    ((M t (1 : Mat)) ^ 3).trace.re = 2 * (1 + t ^ 3) := by
  rw [base_eq ht.le, Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Pi.pow_apply, Fin.sum_univ_two, Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  norm_num [level] <;> ring

private theorem base_mass_slope {t : ℝ} (ht : 0 < t) {Y : Mat} (hP : IsTransverse Y) :
    (cubicFirst (M t 1) (M t Y)).trace.re = 0 := by
  have hz (i : Occupation) : (M t Y) i i = 0 := by
    rcases i with ⟨p, i⟩
    simp [M, relativeRoot, Matrix.diagonal_mul, Matrix.mul_diagonal, hP p i i]
  simp only [base_eq ht.le, cubicFirst, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hz, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, Complex.zero_re]

private theorem hasDerivAt_log_mul {d s : ℝ} (hd : d ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun v : ℝ => Real.log (v * d)) s⁻¹ s := by
  have h := ((hasDerivAt_id s).mul_const d).log (show id s * d ≠ 0 from mul_ne_zero hs hd)
  refine h.congr_deriv ?_
  change (1 : ℝ) * d / (s * d) = s⁻¹
  field_simp [hd, hs] <;> ring

private theorem hasDerivAt_massLog_outer {d s : ℝ} (hd : d ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun v : ℝ => v * Real.log (v * d)) (Real.log (s * d) + 1) s := by
  refine ((hasDerivAt_id s).mul (hasDerivAt_log_mul hd hs)).congr_deriv ?_
  simp [hs]

private theorem base_massLog_derivatives {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hP : IsTransverse Y) :
    let T := fun b : ℝ => ((M t 1 + b • M t Y) ^ 3).trace.re
    let g := fun b : ℝ => T b * Real.log (T b * highDensity t)
    HasDerivAt (deriv g) (2 * (cubicSecond (M t 1) (M t Y)).trace.re) 0 ∧
      (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ g b) := by
  let A : Mat := M t 1
  let Z := M t Y
  let T := fun b : ℝ => ((A + b • Z) ^ 3).trace.re
  let T' := fun b : ℝ => (cubicFirst (A + b • Z) Z).trace.re
  let d := highDensity t
  let g := fun b : ℝ => T b * Real.log (T b * d)
  change HasDerivAt (deriv g) (2 * (cubicSecond A Z).trace.re) 0 ∧
    (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ g b)
  have hT (b : ℝ) : HasDerivAt T (T' b) b := by
    simpa only [T, T', Matrix.mul_one] using hasDerivAt_cube_trace_mul A Z 1 b
  have hT' : HasDerivAt T' (2 * (cubicSecond A Z).trace.re) 0 := by
    simpa only [T', Matrix.mul_one] using hasDerivAt_cube_trace_mul_first A Z 1
  have hT0 : T 0 = 2 * (1 + t ^ 3) := by
    simpa only [T, A, zero_smul, add_zero] using base_mass ht
  have hT'0 : T' 0 = 0 := by
    simpa only [T', A, Z, zero_smul, add_zero] using base_mass_slope ht hP
  have hTne : T 0 ≠ 0 := by rw [hT0]; positivity
  have hd : d ≠ 0 := by dsimp [d, highDensity]; positivity
  have hdT : T 0 * d = 1 := by
    rw [hT0]
    dsimp only [d, highDensity]
    have hbase : (2 * (1 + t ^ 3) : ℝ) ≠ 0 := by positivity
    rw [one_div, mul_inv_cancel₀ hbase]
  have hchain : ∀ᶠ b : ℝ in 𝓝 0,
      HasDerivAt g ((Real.log (T b * d) + 1) * T' b) b := by
    filter_upwards [(hT 0).continuousAt.eventually_ne hTne] with b hb
    exact (hasDerivAt_massLog_outer hd hb).comp b (hT b)
  have hcoeff := ((hasDerivAt_log_mul hd hTne).add_const 1).comp 0 (hT 0)
  have hsecond : HasDerivAt (fun b => (Real.log (T b * d) + 1) * T' b)
      (2 * (cubicSecond A Z).trace.re) 0 := by
    refine (hcoeff.mul hT').congr_deriv ?_
    simp [Function.comp_def, hT'0, hdT]
  exact ⟨hsecond.congr_of_eventuallyEq (hchain.mono fun _ hb => hb.deriv),
    hchain.mono fun _ hb => hb.differentiableAt⟩

private theorem trace_cubicSecond_diagonal_mul (x : Occupation → ℝ) (Z : Mat)
    (hZ : Z.IsHermitian) (w : Occupation → ℝ) :
    (cubicSecond (diagonal fun i => (x i : ℂ)) Z *
      diagonal (fun i => (w i : ℂ))).trace.re =
      ∑ i, ∑ j, w i * ((2 * x i + x j) * ‖Z i j‖ ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, mul_comm _ (w i : ℂ), Complex.re_ofReal_mul,
    cubicSecond_diagonal x Z hZ, Finset.mul_sum]

private theorem entropyPair_sum_eq (x : Occupation → ℝ) (Z : Mat) (hZ : Z.IsHermitian) :
    let B := cubicSecond (diagonal fun i => (x i : ℂ)) Z
    (∑ i, ∑ j, (∫ u in Ioi (0 : ℝ), pairKernel (x i) (x j) u) * ‖Z i j‖ ^ 2) -
      2 * (B * diagonal (fun i => ((3 * Real.log (x i) : ℝ) : ℂ))).trace.re -
      2 * B.trace.re =
      ∑ i, ∑ j, entropyPair (x i) (x j) * ‖Z i j‖ ^ 2 := by
  dsimp only
  let a (i j : Occupation) : ℝ := (2 * x i + x j) * (3 * Real.log (x i) + 1)
  have hflip : (∑ i, ∑ j, a j i * ‖Z i j‖ ^ 2) = ∑ i, ∑ j, a i j * ‖Z i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [entry_norm_flip Z hZ i j]
  have hp (i j : Occupation) :
      entropyPair (x i) (x j) * ‖Z i j‖ ^ 2 =
        (∫ u in Ioi (0 : ℝ), pairKernel (x i) (x j) u) * ‖Z i j‖ ^ 2 -
          (a i j * ‖Z i j‖ ^ 2 + a j i * ‖Z i j‖ ^ 2) := by
    unfold entropyPair a
    ring
  have hmass := trace_cubicSecond_diagonal_mul x Z hZ (fun _ => 1)
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, one_mul] at hmass
  rw [trace_cubicSecond_diagonal_mul x Z hZ, hmass]
  have hsum : (∑ i, ∑ j, a i j * ‖Z i j‖ ^ 2) =
      (∑ i, ∑ j, (3 * Real.log (x i)) * ((2 * x i + x j) * ‖Z i j‖ ^ 2)) +
      (∑ i, ∑ j, (2 * x i + x j) * ‖Z i j‖ ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold a
    ring
  simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hflip, hsum]
  ring

private theorem base_entropy_derivatives {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    let entropy := fun b : ℝ => operatorEntropy (1 / t) 1 (M t (1 + b • Y))
    HasDerivAt (deriv entropy) (2 * entropyQuadratic t Y) 0 ∧
      (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ entropy b) := by
  dsimp only
  simp only [sandwich_line]
  let A : Mat := M t 1
  let Z := M t Y
  let W := gibbsField t
  let L := fun b : ℝ => ((3 : ℝ) • ((A + b • Z) ^ 3 * CFC.log (A + b • Z))).trace.re
  let F := fun b : ℝ => ((A + b • Z) ^ 3 * W).trace.re
  let T := fun b : ℝ => ((A + b • Z) ^ 3).trace.re
  let g := fun b : ℝ => T b * Real.log (T b * highDensity t)
  let entropy := fun b : ℝ => operatorEntropy (1 / t) 1 (A + b • Z)
  change HasDerivAt (deriv entropy) (2 * entropyQuadratic t Y) 0 ∧
    (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ entropy b)
  have hZ : Z.IsHermitian := sandwich_hermitian t hY
  let c : ℝ := min t 1 / 2
  have hc : 0 < c := div_pos (lt_min ht zero_lt_one) (by norm_num)
  have hlevel (i : Occupation) : 2 * c ≤ level t i := by
    have hd : 2 * c = min t 1 := by
      dsimp [c]
      ring
    rw [hd]
    unfold level
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hfloor := eventually_base_floor ht hZ c hc hlevel
  obtain ⟨hL, hLd⟩ := base_trace_log_derivatives ht hZ hc hfloor
  obtain ⟨hg, hgd⟩ := base_massLog_derivatives ht hP
  have hF (b : ℝ) : HasDerivAt F (cubicFirst (A + b • Z) Z * W).trace.re b :=
    hasDerivAt_cube_trace_mul A Z W b
  have hF₂ : HasDerivAt (deriv F) (2 * (cubicSecond A Z * W).trace.re) 0 :=
    (hasDerivAt_cube_trace_mul_first A Z W).congr_of_eventuallyEq
      (Eventually.of_forall fun b => (hF b).deriv)
  have hE : entropy =ᶠ[𝓝 0] (fun b => L b - F b - g b) := by
    filter_upwards [hfloor] with b hb
    have hN : IsStrictlyPositive (A + b • Z) :=
      (IsStrictlyPositive.smul hc isStrictlyPositive_one).of_le hb
    exact operatorEntropy_relative ht hN
  have hnear : ∀ᶠ b : ℝ in 𝓝 0,
      HasDerivAt entropy (deriv L b - deriv F b - deriv g b) b := by
    filter_upwards [hE.eventuallyEq_nhds, hLd, hgd] with b hb hLb hgb
    exact ((hLb.hasDerivAt.sub (hF b).differentiableAt.hasDerivAt).sub
      hgb.hasDerivAt).congr_of_eventuallyEq hb
  change HasDerivAt (deriv L) _ 0 at hL
  change HasDerivAt (deriv g) _ 0 at hg
  refine ⟨?_, hnear.mono fun _ hb => hb.differentiableAt⟩
  refine (((hL.sub hF₂).sub hg).congr_deriv ?_).congr_of_eventuallyEq
    (hnear.mono fun _ hb => hb.deriv)
  have hp := entropyPair_sum_eq (level t) Z hZ
  change _ - 2 * (cubicSecond (diagonal fun i => (level t i : ℂ)) Z * W).trace.re -
    2 * (cubicSecond (diagonal fun i => (level t i : ℂ)) Z).trace.re = _ at hp
  rw [← base_eq ht.le] at hp
  rw [hp, entropyQuadratic_eq_pairSum ht hY]
  change (∑ i : Occupation, ∑ j : Occupation,
    entropyPair (level t i) (level t j) * ‖Z i j‖ ^ 2) = _
  ring

/-- The second derivative of the actual operator entropy on a transverse
relative-root line through the Gibbs base. -/
theorem hasDerivAt_operatorEntropy_transverse_base {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    HasDerivAt (deriv fun b : ℝ => operatorEntropy (1 / t) 1 (M t (1 + b • Y)))
      (2 * entropyQuadratic t Y) 0 :=
  (base_entropy_derivatives ht hY hP).1

theorem operatorEntropy_transverse_base_second_derivative {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    deriv (deriv fun b : ℝ => operatorEntropy (1 / t) 1 (M t (1 + b • Y))) 0 =
      2 * entropyQuadratic t Y :=
  (hasDerivAt_operatorEntropy_transverse_base ht hY hP).deriv

private theorem energy_line_derivatives {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    let energy := fun b : ℝ => relativeEnergy t (1 + b • Y)
    HasDerivAt (deriv energy) (2 * energyQuadratic t Y) 0 ∧
      (∀ b : ℝ, DifferentiableAt ℝ energy b) := by
  dsimp only
  let c₀ := gamma (1 / t)
  let q₀ := c₀ * ((1 / t) ^ 3 - 1)
  let F := cubicForm t c₀ q₀
  let c := F 1 1 1
  let l := F Y 1 1 + F 1 Y 1 + F 1 1 Y
  let q := quadratic F 1 Y
  let k := F Y Y Y
  have hq : q = energyQuadratic t Y := energy_cubicQuadratic_eq ht hY hP
  have hpoly : (fun b : ℝ => relativeEnergy t (1 + b • Y)) =
      fun b => c + b * l + b ^ 2 * q + b ^ 3 * k := by
    funext b
    rw [relativeEnergy_eq ht]
    change F (1 + b • Y) (1 + b • Y) (1 + b • Y) = _
    have add₁ := fun A B C D => (cubicForm_add t c₀ q₀ A B C D).1
    have add₂ := fun A B C D => (cubicForm_add t c₀ q₀ A B C D).2.1
    have add₃ := fun A B C D => (cubicForm_add t c₀ q₀ A B C D).2.2
    have smul₁ := fun A B C => (cubicForm_smul t c₀ q₀ b A B C).1
    have smul₂ := fun A B C => (cubicForm_smul t c₀ q₀ b A B C).2.1
    have smul₃ := fun A B C => (cubicForm_smul t c₀ q₀ b A B C).2.2
    simp only [F, c, l, q, k, quadratic, add₁, add₂, add₃, smul₁, smul₂, smul₃]
    ring
  have hfirst (b : ℝ) : HasDerivAt (fun u : ℝ => c + u * l + u ^ 2 * q + u ^ 3 * k)
      (l + 2 * b * q + 3 * b ^ 2 * k) b := by
    have hi := hasDerivAt_id b
    refine ((((hi.mul_const l).const_add c).add ((hi.fun_pow 2).mul_const q)).add
      ((hi.fun_pow 3).mul_const k)).congr_deriv ?_
    norm_num [id_eq] <;> ring
  have hsecond : HasDerivAt (fun b : ℝ => l + 2 * b * q + 3 * b ^ 2 * k)
      (2 * energyQuadratic t Y) 0 := by
    have hi := hasDerivAt_id (0 : ℝ)
    refine ((((hi.const_mul 2).mul_const q).const_add l).add
      (((hi.fun_pow 2).const_mul 3).mul_const k)).congr_deriv ?_
    norm_num [id_eq, hq] <;> ring
  rw [hpoly]
  exact ⟨hsecond.congr_of_eventuallyEq (Eventually.of_forall fun b => (hfirst b).deriv),
    fun b => (hfirst b).differentiableAt⟩

/-- The actual deficit Hessian at the relative Gibbs base is twice the
difference of the energy and scaled entropy quadratic coefficients. -/
theorem hasDerivAt_operatorDeficit_transverse_base {t : ℝ} (ht : 0 < t) {Y : Mat}
    (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    HasDerivAt (deriv fun b : ℝ => operatorDeficit (1 / t) 1 (M t (1 + b • Y)))
      (2 * (energyQuadratic t Y - alpha (1 / t) * entropyQuadratic t Y)) 0 := by
  obtain ⟨hE, hEd⟩ := energy_line_derivatives ht hY hP
  obtain ⟨hS, hSd⟩ := base_entropy_derivatives ht hY hP
  refine ((hE.sub (hS.const_mul (alpha (1 / t)))).congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [hSd] with b hb
    have hd := (hEd b).hasDerivAt.sub (hb.hasDerivAt.const_mul (alpha (1 / t)))
    exact hd.deriv

theorem transverse_base_deficit_hessian_lower_bound {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {Y : Mat} (hY : Y.IsHermitian) (hP : IsTransverse Y) :
    (9 / 4 : ℝ) * weightedSq t Y ≤
      deriv (deriv fun b : ℝ => operatorDeficit (1 / t) 1 (M t (1 + b • Y))) 0 := by
  rw [(hasDerivAt_operatorDeficit_transverse_base ht hY hP).deriv]
  exact transverse_quadratic_lower_bound ht ht32 hY

end WuColdTransverseBase
