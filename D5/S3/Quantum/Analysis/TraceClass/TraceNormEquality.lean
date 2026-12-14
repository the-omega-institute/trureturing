/- GID: D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact-equality witnesses for the trace norm and their behavior under unitary conjugation. -/

import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import D5.S3.Quantum.Analysis.TraceClass.Pairing
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Equality in the integral trace-norm bound forces a single polar pairing to
attain the norm almost everywhere. On a self-adjoint operator, equality in
that pairing fixes every positive eigenvector and negates every negative
eigenvector. Unitary conjugation carries the eigenbasis without changing the
trace norm.
-/

open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ComplexOrder

namespace TraceClass

section Norming

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem polar_re_pairing (A : TraceClass H) :
    (tracePairing (star (Polar.polarFactor A.1)) A).re = ‖A‖ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let W := star (Polar.polarFactor A.1)
  have h := isTraceClass_mul_coe W A
  change (tracePairing W A).re = _
  rw [tracePairing_apply, trace_eq_of_hilbertBasis h b,
    Complex.re_tsum (summable_trace_diagonal_of_isTraceClass h b), norm_eq_traceNorm,
    traceNorm_eq_of_hilbertBasis _ b]
  simp only [W, Polar.star_polarFactor_mul_self, Polar.absOperator]

/-- In a saturated Bochner trace-norm bound, the polar factor of the average
gives a single operator whose real trace pairing saturates almost everywhere. -/
theorem polarPairing_ae_of_norm_integral_eq {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {F : S → TraceClass H} (hF : Integrable F μ)
    (heq : ‖∫ t, F t ∂μ‖ = ∫ t, ‖F t‖ ∂μ) :
    let W := star (Polar.polarFactor (∫ t, F t ∂μ).1)
    ‖W‖ ≤ 1 ∧ ∀ᵐ t ∂μ, (tracePairing W (F t)).re = ‖F t‖ := by
  let X := ∫ t, F t ∂μ
  let W := star (Polar.polarFactor X.1)
  let L : TraceClass H →L[ℝ] ℝ :=
    Complex.reCLM.comp ((tracePairing W).restrictScalars ℝ)
  have hW : ‖W‖ ≤ 1 := by simpa only [W, norm_star] using Polar.polarFactor_opNorm_le X.1
  refine ⟨hW, ?_⟩
  have hbound (B : TraceClass H) : L B ≤ ‖B‖ := by
    change (tracePairing W B).re ≤ ‖B‖
    calc
      _ ≤ ‖tracePairing W B‖ := Complex.re_le_norm _
      _ ≤ ‖W‖ * ‖B‖ := norm_tracePairingLinearMap_apply_le W B
      _ ≤ ‖B‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (norm_nonneg B)
  have hnon : 0 ≤ᵐ[μ] fun t => ‖F t‖ - L (F t) :=
    ae_of_all _ fun t => sub_nonneg.mpr (hbound (F t))
  have hint := hF.norm.sub (L.integrable_comp hF)
  have hnorm : L X = ‖X‖ := polar_re_pairing X
  have hzero : (∫ t, ‖F t‖ - L (F t) ∂μ) = 0 := by
    rw [integral_sub hF.norm (L.integrable_comp hF), L.integral_comp_comm hF]
    change (∫ t, ‖F t‖ ∂μ) - L X = 0
    rw [hnorm, heq, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hint).1 hzero] with t ht
  exact (sub_eq_zero.mp ht).symm

private theorem abs_on_real_eigenvector (A : H →L[ℂ] H) (s : ℝ) (v : H)
    (hA : IsSelfAdjoint A) (heig : A v = (s : ℂ) • v) :
    CFC.abs A v = ((|s| : ℝ) : ℂ) • v := by
  have hv : (star A * A) v = ((s ^ 2 : ℝ) : ℂ) • v := by
    rw [mul_apply_eq_comp, heig, hA.star_eq, map_smul, heig, smul_smul]
    norm_cast
    rw [pow_two]
  rw [CFC.abs, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ (star_mul_self_nonneg A)]
  have hc : Continuous (fun x : ℝ => (NNReal.sqrt x.toNNReal : ℝ)) := by fun_prop
  rw [QuantumLogEnergy.cfc_apply_eigenvector _ (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg A))
    _ _ hv _ hc.continuousOn]
  congr 2
  simp [Real.coe_sqrt, Real.coe_toNNReal _, sq_nonneg, Real.sqrt_sq_eq_abs]

omit [CompleteSpace H] in
private theorem contraction_eq_of_unit_inner {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1)
    {v : H} (hn : ‖v‖ = 1) (hi : (⟪v, W v⟫_ℂ).re = 1) : W v = v := by
  have h1 : ‖W v‖ ≤ 1 := by simpa [hn] using W.le_of_opNorm_le hW v
  have h2 : (⟪W v, v⟫_ℂ).re = 1 := by
    rw [← inner_conj_symm]
    simpa only [Complex.conj_re] using hi
  have hzero : ‖W v - v‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, hn]
    change ‖W v‖ ^ 2 - 2 * (⟪W v, v⟫_ℂ).re + 1 ^ 2 ≤ 0
    rw [h2]
    nlinarith [(sq_le_sq₀ (norm_nonneg (W v)) zero_le_one).mpr h1]
  have hnorm : ‖W v - v‖ = 0 := by
    apply le_antisymm ?_ (norm_nonneg _)
    by_contra! hpos
    exact (not_lt_of_ge hzero) (sq_pos_of_pos hpos)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

set_option maxHeartbeats 450000 in
/-- A norming contraction for a self-adjoint trace-class operator fixes its
positive basis eigenvectors and negates its negative basis eigenvectors. -/
theorem tracePairing_norming_acts_on_eigenbasis {A : TraceClass H} (hA : IsSelfAdjoint A.1)
    {w : Set H} (b : HilbertBasis w ℂ H) (s : w → ℝ)
    (heig : ∀ i, A.1 (b i) = (s i : ℂ) • b i) {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1)
    (heq : (tracePairing W A).re = ‖A‖) (i : w) :
    (0 < s i → W (b i) = b i) ∧ (s i < 0 → W (b i) = - b i) := by
  let d (k : w) := (⟪b k, W (b k)⟫_ℂ).re
  have hd (k : w) : |d k| ≤ 1 := by
    have hb := b.orthonormal.norm_eq_one k
    have hWb : ‖W (b k)‖ ≤ 1 := by simpa [hb] using W.le_of_opNorm_le hW (b k)
    dsimp [d]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (by simpa only [hb, one_mul] using hWb))
  have ha (k : w) : (⟪b k, CFC.abs A.1 (b k)⟫_ℂ).re = |s k| := by
    rw [abs_on_real_eigenvector A.1 (s k) (b k) hA (heig k), inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have hwa (k : w) : (⟪b k, (W * A.1) (b k)⟫_ℂ).re = s k * d k := by
    rw [mul_apply_eq_comp, heig k, map_smul, inner_smul_right]
    simp [d, Complex.mul_re]
  have htrace := summable_trace_diagonal_of_isTraceClass (isTraceClass_mul_coe W A) b
  have hleft : Summable (fun k => s k * d k) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, hwa] using
      (Complex.reCLM.summable htrace)
  have hright : Summable (fun k => |s k|) := by
    simpa only [ha] using summable_inner_abs_of_hilbertBasis A.2 b
  rw [tracePairing_apply, trace_eq_of_hilbertBasis _ b, Complex.re_tsum htrace,
    norm_eq_traceNorm, traceNorm_eq_of_hilbertBasis _ b] at heq
  simp_rw [hwa, ha] at heq
  have hle (k : w) : s k * d k ≤ |s k| := by
    calc
      _ ≤ |s k * d k| := le_abs_self _
      _ = |s k| * |d k| := abs_mul _ _
      _ ≤ |s k| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)
  have hs : s i * d i = |s i| := by
    apply le_antisymm (hle i)
    apply le_of_not_gt
    intro h
    exact (ne_of_lt (Summable.tsum_lt_tsum hle h hleft hright)) heq
  constructor
  · intro hp
    have hi : d i = 1 := by
      apply mul_left_cancel₀ hp.ne'
      simpa [abs_of_pos hp] using hs
    exact contraction_eq_of_unit_inner hW (b.orthonormal.norm_eq_one i) hi
  · intro hn
    have hi : d i = -1 := by
      apply mul_left_cancel₀ hn.ne
      simpa [abs_of_neg hn] using hs
    have hneg : ‖-W‖ ≤ 1 := by simpa using hW
    have hval : (⟪b i, (-W) (b i)⟫_ℂ).re = 1 := by
      change (⟪b i, -W (b i)⟫_ℂ).re = 1
      simp only [inner_neg_right, Complex.neg_re]
      change - d i = 1
      rw [hi]
      norm_num
    have h := contraction_eq_of_unit_inner hneg (b.orthonormal.norm_eq_one i) hval
    have h' : - W (b i) = b i := h
    exact neg_eq_iff_eq_neg.mp h'

/-- The absolute eigenvalues of a self-adjoint trace-class operator are summable
on the full basis, even when the basis itself has not been assumed countable. -/
theorem summable_abs_eigenvalues {A : TraceClass H} (hA : IsSelfAdjoint A.1)
    {w : Set H} (e : HilbertBasis w ℂ H) (s : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (s i : ℂ) • e i) : Summable (fun i => |s i|) := by
  have ha (i : w) : (⟪e i, CFC.abs A.1 (e i)⟫_ℂ).re = |s i| := by
    rw [abs_on_real_eigenvector A.1 (s i) (e i) hA (heig i), inner_smul_right,
      inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
    simp
  simpa only [ha] using summable_inner_abs_of_hilbertBasis A.2 e

theorem countable_nonzero_eigenvalues {A : TraceClass H} (hA : IsSelfAdjoint A.1)
    {w : Set H} (e : HilbertBasis w ℂ H) (s : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (s i : ℂ) • e i) : Set.Countable {i | s i ≠ 0} := by
  simpa only [Function.support, abs_ne_zero] using
    (summable_abs_eigenvalues hA e s heig).countable_support

end Norming

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Conjugate a trace-class operator by a unitary isomorphism of its Hilbert space. -/
def traceConjugate (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K) : TraceClass K :=
  TraceClass.ofOperator (U.conjStarAlgEquiv A.1) (by
    rw [U.conjStarAlgEquiv_apply, ← mul_def, ← mul_def]
    exact isTraceClass_mul_mul A.2)

@[simp] theorem traceConjugate_symm (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K) :
    traceConjugate U.symm (traceConjugate U A) = A := by
  apply Subtype.ext
  change U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv A.1) = A.1
  exact U.conjStarAlgEquiv.symm_apply_apply _

private theorem norm_traceConjugate_le (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K) :
    ‖traceConjugate U A‖ ≤ ‖A‖ := by
  rw [TraceClass.norm_eq_traceNorm, TraceClass.norm_eq_traceNorm]
  let left := U.toLinearIsometry.toContinuousLinearMap
  let right := U.symm.toLinearIsometry.toContinuousLinearMap
  have hc : (traceConjugate U A).1 = left * A.1 * right := by
    ext x
    simp [traceConjugate, left, right, mul_apply_eq_comp]
  have htc : IsTraceClass (left * A.1 * right) := hc ▸ (traceConjugate U A).2
  have hleft : ‖left‖ ≤ 1 := U.toLinearIsometry.norm_toContinuousLinearMap_le
  have hright : ‖right‖ ≤ 1 := U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hnorm : 0 ≤ traceNorm A.1 A.2 := by
    rw [← TraceClass.norm_eq_traceNorm]
    exact norm_nonneg A
  have hmul := traceNorm_mul_mul_le A.2 htc
  have hbound : ‖left‖ * traceNorm A.1 A.2 * ‖right‖ ≤ traceNorm A.1 A.2 := by
    calc
      _ ≤ 1 * traceNorm A.1 A.2 * 1 := by
        gcongr
      _ = _ := by rw [one_mul, mul_one]
  have hnorm_eq : traceNorm (traceConjugate U A).1 (traceConjugate U A).2 =
      traceNorm (left * A.1 * right) htc := by congr 1
  exact hnorm_eq.le.trans (hmul.trans hbound)

theorem norm_traceConjugate (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K) :
    ‖traceConjugate U A‖ = ‖A‖ := by
  apply le_antisymm (norm_traceConjugate_le U A)
  simpa only [traceConjugate_symm] using norm_traceConjugate_le U.symm (traceConjugate U A)

theorem traceConjugate_apply (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K) (x : K) :
    (traceConjugate U A).1 (U x) = U (A.1 x) := by
  change U (A.1 (U.symm (U x))) = _
  rw [U.symm_apply_apply]

theorem traceConjugate_selfAdjoint (U : K ≃ₗᵢ[ℂ] K) (A : TraceClass K)
    (hA : IsSelfAdjoint A.1) : IsSelfAdjoint (traceConjugate U A).1 := by
  apply isSelfAdjoint_iff.mpr
  change star (U.conjStarAlgEquiv A.1) = U.conjStarAlgEquiv A.1
  rw [← map_star, hA.star_eq]

end
end TraceClass
