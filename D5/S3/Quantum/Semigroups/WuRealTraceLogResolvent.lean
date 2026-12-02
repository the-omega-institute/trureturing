/- GID: D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent
   generality: G
   mirror-B: D5/B/S3/Quantum/Semigroups/WuRealTraceLogResolvent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Whole-matrix cubic CFC trace logarithm on the real resolvent axis with a cancellation bound. -/

import D5.S3.Divergence.AudenaertBinaryHolevoBound
import D5.S3.Quantum.Tomography.PurityPythagorasDecomposition

/-! The cubic trace logarithm as an integral of a combined real resolvent kernel. -/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WuRealTraceLogResolvent

open D5.S3.Divergence.AudenaertBinaryHolevoBound
  (inverse_shift_norm_bound matrix_log_resolvent_integral)
open D5.S3.Quantum.Tomography.PurityPythagorasDecomposition
  (trace_mul_real_of_hermitian)

/-- The two terms in the matrix integrand are combined before taking the trace. -/
def cubicResolventKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  (1 + s)⁻¹ • (A ^ 3) - A ^ 3 * (A + s • 1)⁻¹

/-- Cancellation at the matrix level, including shift zero. -/
theorem cubicResolventKernel_eq_factored {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    cubicResolventKernel A s = (1 + s)⁻¹ • (A ^ 3 * (A - 1) * (A + s • 1)⁻¹) := by
  let S := A + s • (1 : Matrix ι ι ℂ)
  have hshift : S.PosDef := hA.add_posSemidef (Matrix.PosSemidef.one.smul hs)
  have hright : S * S⁻¹ = 1 :=
    S.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det S).mp hshift.isUnit)
  have hsub : A - 1 = S - (1 + s) • (1 : Matrix ι ι ℂ) := by
    dsimp only [S]
    rw [add_smul, one_smul, add_sub_add_right_eq_sub]
  have hscalar : (1 + s)⁻¹ * (1 + s) = 1 :=
    inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one hs).ne'
  have hcancel : (1 + s)⁻¹ • ((A - 1) * S⁻¹) = (1 + s)⁻¹ • 1 - S⁻¹ := by
    rw [hsub, sub_mul, hright, Matrix.smul_mul, one_mul, smul_sub, smul_smul,
      hscalar, one_smul]
  change (1 + s)⁻¹ • (A ^ 3) - A ^ 3 * S⁻¹ = (1 + s)⁻¹ • (A ^ 3 * (A - 1) * S⁻¹)
  calc
    _ = A ^ 3 * ((1 + s)⁻¹ • 1 - S⁻¹) := by
      rw [mul_sub, Matrix.mul_smul, mul_one]
    _ = A ^ 3 * ((1 + s)⁻¹ • ((A - 1) * S⁻¹)) := congrArg (A ^ 3 * ·) hcancel.symm
    _ = _ := by rw [Matrix.mul_smul, ← mul_assoc]

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
/-- A positive spectral floor gives a product of two reciprocal bounds on the
combined kernel in operator norm. -/
theorem norm_cubicResolventKernel_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hfloor : c • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ A) :
    ‖cubicResolventKernel A s‖ ≤ ‖A ^ 3 * (A - 1)‖ * ((1 + s)⁻¹ * (c + s)⁻¹) := by
  have hA : A.PosDef :=
    ((IsStrictlyPositive.smul hc isStrictlyPositive_one).of_le hfloor).posDef
  have hscalar : 0 ≤ (1 + s)⁻¹ := inv_nonneg.mpr (add_nonneg zero_le_one hs)
  rw [cubicResolventKernel_eq_factored A hA hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hscalar]
  calc
    _ ≤ (1 + s)⁻¹ * (‖A ^ 3 * (A - 1)‖ * ‖(A + s • 1)⁻¹‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) hscalar
    _ ≤ (1 + s)⁻¹ * (‖A ^ 3 * (A - 1)‖ * (c + s)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (inverse_shift_norm_bound A c s hc hs hfloor)
          (norm_nonneg _)) hscalar
    _ = _ := by ring

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
/-- The factored matrix kernel and the real trace of the combined kernel are
integrable on the positive axis. The complex trace of the cubic CFC logarithm
equals the real resolvent integral embedded in ℂ. -/
theorem cubic_trace_log_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) :
    IntegrableOn (fun s : ℝ => (1 + s)⁻¹ • (A ^ 3 * (A - 1) * (A + s • 1)⁻¹)) (Ioi 0) ∧
    IntegrableOn (fun s : ℝ => (cubicResolventKernel A s).trace.re) (Ioi 0) ∧
    ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace =
      ((3 * (∫ s in Ioi (0 : ℝ), (cubicResolventKernel A s).trace.re) : ℝ) : ℂ) := by
  let K (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
    (1 + s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + s • 1)⁻¹
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulLeft ℝ (A ^ 3)).toContinuousLinearMap
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  obtain ⟨hK, hlog⟩ : IntegrableOn K (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), K s) = CFC.log A :=
    matrix_log_resolvent_integral A hA
  have hcombine (s : ℝ) : L (K s) = cubicResolventKernel A s := by
    change A ^ 3 * K s = cubicResolventKernel A s
    simp only [K, cubicResolventKernel, mul_sub, Matrix.mul_smul, mul_one]
  have hfactored : IntegrableOn
      (fun s : ℝ => (1 + s)⁻¹ • (A ^ 3 * (A - 1) * (A + s • 1)⁻¹)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (L.integrable_comp hK) ?_ measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    exact (hcombine s).trans (cubicResolventKernel_eq_factored A hA hs.le)
  have htrace : IntegrableOn (fun s : ℝ => (cubicResolventKernel A s).trace.re) (Ioi 0) := by
    refine IntegrableOn.congr_fun (T.integrable_comp hfactored) ?_ measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.trace.re)
      (cubicResolventKernel_eq_factored A hA hs.le).symm
  have hvalue : (A ^ 3 * CFC.log A).trace.re =
      ∫ s in Ioi (0 : ℝ), (cubicResolventKernel A s).trace.re := by
    calc
      _ = T (L (∫ s in Ioi (0 : ℝ), K s)) := congrArg (fun M => T (L M)) hlog.symm
      _ = ∫ s in Ioi (0 : ℝ), T (L (K s)) := ((T.comp L).integral_comp_comm hK).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s _
        exact congrArg T (hcombine s)
  have hlogHermitian : (CFC.log A).IsHermitian := by
    change IsSelfAdjoint (cfc Real.log A)
    exact cfc_predicate Real.log A
  refine ⟨hfactored, htrace, ?_⟩
  rw [Matrix.trace_smul, trace_mul_real_of_hermitian _ _ (hA.isHermitian.pow 3) hlogHermitian,
    Complex.real_smul, ← Complex.ofReal_mul, hvalue]

end WuRealTraceLogResolvent
