/- GID: D5/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual extended spectral entropy of normalized operators with a scalar cap. -/
/-
operator_cap_entropy_lower:
  proof_shape: content
  escape_witness: The complete native eigenvalue family has unconditional mass one;
    its pointwise logarithmic lower bound is summed in ENNReal without any
    finite-entropy or faithful-state assumption.
admission_basis: none
The full physical consumer and its admission assessment remain unfinished.
-/

import D5.S3.Quantum.Analysis.TraceClass.SpectralEnergy

noncomputable section
open scoped ComplexOrder InnerProductSpace ENNReal

namespace QuantumLogEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A scalar operator cap gives an entropy floor for the actual full spectral series.
The trace is one, the zero eigenspace is allowed, and the entropy may be infinite. -/
theorem operator_cap_entropy_lower (rho : Reference H)
    (htrace : (trace rho.1.1 (TraceClass.isTraceClass_coe rho.1)).re = 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcap : rho.1.1 ≤ (c : ℂ) • (1 : H →L[ℂ] H)) :
    ENNReal.ofReal (-Real.log c) ≤ spectralEntropy rho := by
  let R := nativeResolution rho
  have hdiag (i : R.index) : diagonal R.basis rho.1 i = R.values i := by
    simp only [diagonal, R.eigen i, inner_smul_right, inner_self_eq_norm_sq_to_K,
      R.basis.orthonormal.1 i, one_pow, Complex.ofReal_one, mul_one,
      Complex.ofReal_re]
    norm_num
  have hmass : HasSum R.values 1 := by
    have hh := diagonal_hasSum R.basis rho.1
    rw [htrace] at hh
    exact hh.congr_fun (fun i => (hdiag i).symm)
  have hvalue (i : R.index) : R.values i ≤ c := by
    have hi := (((c : ℂ) • (1 : H →L[ℂ] H) - rho.1.1).nonneg_iff_isPositive.mp
      (sub_nonneg.mpr hcap)).re_inner_nonneg_right (R.basis i)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_sub_right, inner_smul_right,
      R.eigen i, inner_self_eq_norm_sq_to_K, R.basis.orthonormal.1 i,
      one_pow, Complex.ofReal_one, mul_one, Complex.sub_re, Complex.ofReal_re] at hi
    norm_num at hi
    linarith
  have hlogc : 0 ≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc.le hc1)
  have hpoint (i : R.index) :
      ENNReal.ofReal (R.values i * (-Real.log c)) ≤
        ENNReal.ofReal (-R.values i * Real.log (R.values i)) := by
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : R.values i = 0
    · simp [hz]
    · have hp := lt_of_le_of_ne (R.nonneg i) (Ne.symm hz)
      have hl := Real.log_le_log hp (hvalue i)
      nlinarith [mul_nonneg (R.nonneg i) (sub_nonneg.mpr hl)]
  have hleft : (∑' i : R.index, ENNReal.ofReal (R.values i * (-Real.log c))) =
      ENNReal.ofReal (-Real.log c) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (R.nonneg i) hlogc)
      (hmass.summable.mul_right _), hmass.summable.tsum_mul_right,
      hmass.tsum_eq, one_mul]
  rw [← hleft]
  exact ENNReal.tsum_le_tsum hpoint

#print axioms operator_cap_entropy_lower

end QuantumLogEnergy
