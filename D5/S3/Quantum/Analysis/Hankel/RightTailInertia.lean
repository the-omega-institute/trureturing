/- GID: D5/S3/Quantum/Analysis/Hankel/RightTailInertia
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/RightTailInertia
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Right-tail inertia and the convergent negative spectral correction. -/

import D5.S3.Quantum.Analysis.Hankel.SignedEigenbasis
import D5.S3.Quantum.Analysis.Hankel.SpectralTrace
import D5.S3.Quantum.Analysis.Hankel.TailCompression

/-! The right-tail spectral theorem and the negative-spectral trace correction. -/

section

open InnerProductSpace Set ContinuousLinearMap Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def tailUnitary (r : ℝ) : Tail r ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (tailTranslate r)
    (fun u => ⟨tailUntranslate r u, tailTranslate_untranslate r u⟩)

private theorem tailUnitary_compression (r : ℝ) (hr : 0 ≤ r) (u : H) :
    tailUnitary r (rightTailCompression r hr ((tailUnitary r).symm u)) = shiftedOperator r u := by
  have hpre : (tailUnitary r).symm u = tailUntranslate r u := by
    apply (tailUnitary r).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (tailTranslate_untranslate r u).symm
  rw [hpre]
  exact rightTailCompression_translated r hr u

private theorem zero_eigenspace_eq_bot (r : ℝ) (hr : 0 ≤ r) :
    Module.End.eigenspace (shiftedOperator r).toLinearMap 0 = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have h := Module.End.mem_eigenspace_iff.mp hu
  simp only [zero_smul, ContinuousLinearMap.coe_coe] at h
  exact shiftedOperator_injective r hr (h.trans (map_zero _).symm)

/-- After the unitary translation on Lebesgue L², the actual right-tail compression has a
complete real nonzero eigenbasis with infinitely many indices of each strict sign. Zero is in
its spectrum, and both signs of eigenvalue occur in every neighborhood of zero. -/
theorem right_tail_inertia (r : ℝ) (hr : 0 ≤ r) :
    let T := (tailUnitary r).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((rightTailCompression r hr).comp
        (tailUnitary r).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    T = shiftedOperator r ∧ IsSelfAdjoint T ∧ IsTraceClass T ∧ Function.Injective T ∧
      Module.End.eigenspace T.toLinearMap 0 = ⊥ ∧ (0 : ℂ) ∈ spectrum ℂ T ∧
      (∀ ε > (0 : ℝ), (∃ t ∈ Ioo 0 ε, Module.End.HasEigenvalue T.toLinearMap (t : ℂ)) ∧
        (∃ t ∈ Ioo (-ε) 0, Module.End.HasEigenvalue T.toLinearMap (t : ℂ))) ∧
      ∃ (w : Set H) (b : HilbertBasis w ℂ H) (eigval : w → ℝ),
        (∀ i, T (b i) = (eigval i : ℂ) • b i) ∧
        (∀ i, eigval i ≠ 0) ∧ Set.Infinite {i | 0 < eigval i} ∧
        Set.Infinite {i | eigval i < 0} := by
  dsimp only
  have hT : (tailUnitary r).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((rightTailCompression r hr).comp
        (tailUnitary r).symm.toContinuousLinearEquiv.toContinuousLinearMap) = shiftedOperator r := by
    ext1 u
    exact tailUnitary_compression r hr u
  rw [hT]
  have hself : IsSelfAdjoint (shiftedOperator r) := by
    change star (shiftedOperator r) = shiftedOperator r
    rw [star_eq_adjoint, shiftedOperator_selfAdjoint r hr]
  exact ⟨rfl, hself, shiftedOperator_isTraceClass r hr, shiftedOperator_injective r hr,
    zero_eigenspace_eq_bot r hr, shiftedOperator_zero_mem_spectrum r hr,
    shiftedOperator_signed_eigenvalues_approach_zero r hr, shiftedOperator_exists_signed_eigenbasis r hr⟩

/-- The convergent negative spectral sum gives the excess above π²/2 in the
trace-norm expression for the large-spacing coefficient. -/
theorem large_spacing_trace_expression_of_negative_spectrum :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (eigval : w → ℝ),
      (∀ i, shiftedOperator 0 (b i) = (eigval i : ℂ) • b i) ∧
      Set.Infinite {i | eigval i < 0} ∧
      Summable (fun i : {i // eigval i < 0} => |eigval i.val|) ∧
      8 * π ^ 2 * traceNorm (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) =
        π ^ 2 / 2 + 16 * π ^ 2 * ∑' i : {i // eigval i < 0}, |eigval i.val| := by
  obtain ⟨w,b,eigval,heig,_,_,hneg⟩ := shiftedOperator_exists_signed_eigenbasis 0 le_rfl
  have hself : IsSelfAdjoint (shiftedOperator 0) := by
    change star (shiftedOperator 0) = shiftedOperator 0
    rw [star_eq_adjoint, shiftedOperator_selfAdjoint 0 le_rfl]
  obtain ⟨hs, he⟩ := traceNorm_sub_trace_eq_negative_sum b (shiftedOperator 0) hself
    (shiftedOperator_isTraceClass 0 le_rfl) eigval heig
  have ht : (trace (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl)).re = 1/16 := by
    rw [originalOperator_trace]
    norm_num
  rw [ht] at he
  refine ⟨w,b,eigval,heig,hneg,hs,?_⟩
  have hn := congrArg (fun n : ℝ => (8 * π ^ 2) * n) (sub_eq_iff_eq_add.mp he)
  rw [hn]
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end
