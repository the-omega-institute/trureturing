/- GID: D5/S3/Quantum/Analysis/Hankel/SpectralTrace
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Hankel trace at zero and the negative spectral contribution to the trace norm. -/

import D5.S3.Quantum.Analysis.Hankel.ExponentialSeries
import D5.S3.Quantum.Analysis.Hankel.SignedEigenbasis
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization
import D5.S3.Quantum.Analysis.TraceClass.Pairing
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The trace at zero and its decomposition by real eigenvalue sign. -/

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel

private theorem half_rate_inverse_square_sum :
    (∑' q : ℕ, 1 / (rate q) ^ 2) = π ^ 2 / 2 := by
  let f (n : ℕ) := 1 / (n : ℝ) ^ 2
  have h : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    h.summable.comp_injective (fun m n eq => by omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    h.summable.comp_injective (fun m n eq => by omega)
  have hsplit := tsum_even_add_odd he ho
  rw [h.tsum_eq] at hsplit
  have hscale : (∑' n : ℕ, f (2 * n)) = (π ^ 2 / 6) / 4 := by
    have hpt (n : ℕ) : f (2 * n) = (1 / 4 : ℝ) * f n := by
      simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, div_mul_eq_div_div]
      ring
    simp_rw [hpt]
    rw [tsum_mul_left, h.tsum_eq]
    ring
  have hn (n : ℕ) : 1 / rate n ^ 2 = 4 * f (2 * n + 1) := by
    unfold rate f
    push_cast
    rw [show 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) by ring, mul_pow]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, div_mul_eq_div_div]
    ring
  simp_rw [hn]
  rw [tsum_mul_left]
  linarith

end D5.S3.Quantum.Analysis.Hankel

end

section

open Real MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem traceFunctional_apply (T : TraceClass H) :
    TraceClass.tracePairing (1 : H →L[ℂ] H) T = trace T.1 (TraceClass.isTraceClass_coe T) := by
  rw [TraceClass.tracePairing_apply]
  generalize (TraceClass.isTraceClass_mul_coe (1 : H →L[ℂ] H) T) = hp
  revert hp
  rw [one_mul]
  intro _
  rfl

private theorem traceFunctional_rankOne (v w : H) :
    TraceClass.tracePairing (1 : H →L[ℂ] H) (rankOneTrace v w) = ⟪w,v⟫_ℂ := by
  rw [traceFunctional_apply]
  obtain ⟨idx,b,_⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [trace_eq_of_hilbertBasis _ b]
  change (∑' i, ⟪b i, rankOne ℂ v w (b i)⟫_ℂ) = _
  simp_rw [rankOne_apply, inner_smul_right]
  exact b.tsum_inner_mul_inner w v

private theorem expVector_inner_linear {α : ℝ} (hα : 0 < α) :
    ⟪expVector hα, linearExpVector hα⟫_ℂ = ((1 / (2 * α)^2 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have ht : (∫ x, ⟪expVector hα x, linearExpVector hα x⟫_ℂ ∂μ) =
      ↑(∫ x, x * exp (-(2 * α * x)) ∂μ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(expProfile_mem hα).coeFn_toLp, (linearExpProfile_mem hα).coeFn_toLp] with x hx hg
    change ⟪(expProfile_mem hα).toLp (expProfile α) x,
      (linearExpProfile_mem hα).toLp (linearExpProfile α) x⟫_ℂ = _
    rw [hx,hg, expProfile, linearExpProfile]
    change (↑(x * exp (-(α * x))) : ℂ) * conj (↑(exp (-(α*x))) : ℂ) = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, ← exp_add]
    congr 1
    ring
  rw [ht]
  have hx : (∫ x, x * exp (-(2 * α * x)) ∂μ) =
      ∫ x, x ^ ((2 : ℝ)-1) * exp (-(2 * α * x)) ∂μ := by rw [show (2 : ℝ) - 1 = 1 by norm_num]; simp only [rpow_one]
  rw [hx, integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2 * α) (by norm_num) (by positivity)]
  have hg : Gamma (2 : ℝ) = 1 := by
    convert (Real.Gamma_nat_eq_factorial 1) using 1 <;> norm_num
  rw [hg, show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  norm_cast
  ring

private theorem zeroSummand_trace (q : ℕ) :
    TraceClass.tracePairing (1 : H →L[ℂ] H) (shiftSummandTrace 0 (rate_pos q)) =
      ((1 / (2 * rate q ^ 2) : ℝ) : ℂ) := by
  simp only [shiftSummandTrace, mul_zero, zero_mul, neg_zero, exp_zero, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul, zero_add, map_add, traceFunctional_rankOne]
  have h := expVector_inner_linear (rate_pos q)
  have hc : ⟪linearExpVector (rate_pos q), expVector (rate_pos q)⟫_ℂ =
      ((1 / (2 * rate q)^2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (linearExpVector (rate_pos q)) (expVector (rate_pos q)), h,
      Complex.conj_ofReal]
  rw [h, hc, ← Complex.ofReal_add]
  congr 1
  ring

set_option maxHeartbeats 400000 in
theorem originalOperator_trace : trace (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) =
    (1 / 16 : ℂ) := by
  let f (q : ℕ) := shiftSummandTrace 0 (rate_pos q)
  have hs : Summable f :=
    Summable.of_norm_bounded (summable_hankel_tail_trace_majorant 0 le_rfl)
      (fun q => shiftSummandTrace_norm_le 0 le_rfl (rate_pos q))
  let c : ℂ := (1 / (4 * π ^ 2) : ℝ)
  let T : TraceClass H := c • ∑' q, f q
  have hT : T.1 = shiftedOperator 0 := by
    change traceClassForget T = _
    rw [show T = c • ∑' q, f q from rfl, map_smul, traceClassForget.map_tsum hs]
    rfl
  have hsumval : (∑' q : ℕ, 1 / (2 * rate q ^ 2)) = (π ^ 2) / 4 := by
    have he (q : ℕ) : 1 / (2 * rate q ^ 2) = (1 / rate q ^ 2) / 2 := by
      rw [div_mul_eq_div_div, div_right_comm]
    simp_rw [he]
    rw [tsum_div_const, half_rate_inverse_square_sum]
    ring
  calc
    _ = trace T.1 (TraceClass.isTraceClass_coe T) := by
      have he : TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) = T :=
        Subtype.ext hT.symm
      let value (A : TraceClass H) := trace A.1 (TraceClass.isTraceClass_coe A)
      change value (TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl)) = value T
      exact congrArg value he
    _ = TraceClass.tracePairing (1 : H →L[ℂ] H) T := (traceFunctional_apply T).symm
    _ = c * ∑' q : ℕ, ((1 / (2 * rate q ^ 2) : ℝ) : ℂ) := by
      rw [show T = c • ∑' q, f q from rfl, map_smul, (TraceClass.tracePairing 1).map_tsum hs, smul_eq_mul]
      simp only [f, zeroSummand_trace]
    _ = _ := by
      have hcast : Complex.ofReal (∑' q : ℕ, 1 / (2 * rate q ^ 2)) =
          ∑' q : ℕ, ((1 / (2 * rate q ^ 2) : ℝ) : ℂ) :=
        Complex.ofReal_tsum (fun q : ℕ => 1 / (2 * rate q ^ 2))
      rw [← hcast, hsumval]
      unfold c
      norm_cast
      field_simp [Real.pi_ne_zero]
      norm_num

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace ContinuousLinearMap Set
open scoped InnerProductSpace ComplexOrder

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem diagonal_of_eigenvalue {w : Set V} (b : HilbertBasis w ℂ V)
    (T : V →L[ℂ] V) (eigenvalue : w → ℝ)
    (eig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) (i : w) :
    ⟪b i, T (b i)⟫_ℂ = (eigenvalue i : ℂ) := by
  rw [eig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  simp

private theorem absolute_diagonal {w : Set V} (b : HilbertBasis w ℂ V)
    (T : V →L[ℂ] V) (hT : IsSelfAdjoint T) (eigenvalue : w → ℝ)
    (eig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) (i : w) :
    (⟪b i, CFC.abs T (b i)⟫_ℂ).re = |eigenvalue i| := by
  have heq : CFC.abs T = cfc (abs : ℝ → ℝ) T := by
    simpa only [Real.norm_eq_abs] using CFC.abs_eq_cfc_norm T hT
  have habs (j : w) : CFC.abs T (b j) = ((|eigenvalue j| : ℝ) : ℂ) • b j := by
    rw [heq]
    exact QuantumLogEnergy.cfc_apply_eigenvector T hT _ _ (eig j) _ continuous_abs.continuousOn
  rw [diagonal_of_eigenvalue b (CFC.abs T) (fun j => |eigenvalue j|) habs i, Complex.ofReal_re]

private theorem spectral_trace_and_norm {w : Set V} (b : HilbertBasis w ℂ V)
    (T : V →L[ℂ] V) (hT : IsSelfAdjoint T) (htrace : IsTraceClass T) (eigenvalue : w → ℝ)
    (eig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) :
    Summable (fun i => |eigenvalue i|) ∧
      (trace T htrace).re = ∑' i, eigenvalue i ∧
      traceNorm T htrace = ∑' i, |eigenvalue i| := by
  have hn := absolute_diagonal b T hT eigenvalue eig
  have hd := diagonal_of_eigenvalue b T eigenvalue eig
  have hs := summable_trace_diagonal_of_isTraceClass htrace b
  refine ⟨(summable_inner_abs_of_hilbertBasis htrace b).congr hn, ?_, ?_⟩
  · rw [trace_eq_of_hilbertBasis htrace b]
    change Complex.reCLM (∑' i, ⟪b i, T (b i)⟫_ℂ) = _
    rw [Complex.reCLM.map_tsum hs]
    congr 1
    funext i
    simp only [hd, Complex.reCLM_apply, Complex.ofReal_re]
  · rw [traceNorm_eq_of_hilbertBasis htrace b]
    exact tsum_congr hn

private theorem abs_sub_eq_twice_negative_part (x : ℝ) :
    |x| - x = 2 * (if x < 0 then |x| else 0) := by
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx]
    ring
  · simp [hx, abs_of_nonneg (le_of_not_gt hx)]

private theorem negative_part_tsum {ι : Type*} (eigenvalue : ι → ℝ)
    (hs : Summable (fun i => |eigenvalue i|)) :
    (∑' i, |eigenvalue i|) - (∑' i, eigenvalue i) =
      2 * ∑' i : {i // eigenvalue i < 0}, |eigenvalue i.val| := by
  classical
  have hbound (i : ι) : ‖eigenvalue i‖ ≤ |eigenvalue i| := by rw [Real.norm_eq_abs]
  have hall : Summable eigenvalue := Summable.of_norm_bounded hs hbound
  have hdiff : (∑' i, (|eigenvalue i| - eigenvalue i)) =
      (∑' i, |eigenvalue i|) - (∑' i, eigenvalue i) := hs.tsum_sub hall
  rw [← hdiff]
  simp_rw [abs_sub_eq_twice_negative_part]
  rw [tsum_mul_left]
  congr 1
  exact (tsum_subtype {i | eigenvalue i < 0} (fun i => |eigenvalue i|)).symm

theorem traceNorm_sub_trace_eq_negative_sum {w : Set V} (b : HilbertBasis w ℂ V)
    (T : V →L[ℂ] V) (hT : IsSelfAdjoint T) (htrace : IsTraceClass T) (eigenvalue : w → ℝ)
    (eig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) :
    Summable (fun i : {i // eigenvalue i < 0} => |eigenvalue i.val|) ∧
      traceNorm T htrace - (trace T htrace).re =
        2 * ∑' i : {i // eigenvalue i < 0}, |eigenvalue i.val| := by
  obtain ⟨hs, ht, hn⟩ := spectral_trace_and_norm b T hT htrace eigenvalue eig
  exact ⟨hs.subtype {i | eigenvalue i < 0}, by
    rw [hn, ht]
    exact negative_part_tsum eigenvalue hs⟩

end
end D5.S3.Quantum.Analysis.Hankel

end
