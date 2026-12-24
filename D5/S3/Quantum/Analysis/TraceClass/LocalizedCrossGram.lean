/- GID: D5/S3/Quantum/Analysis/TraceClass/LocalizedCrossGram
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/LocalizedCrossGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-norm identification and finite tails for countable localized mixed Gram sums. -/

import D5.S3.Quantum.Analysis.TraceClass.Banach

/-! # Trace-norm convergence of matched output slices -/

set_option autoImplicit false

namespace TraceClass

open HilbertSchmidt
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The product of the two localized Hilbert–Schmidt square-root sums in a common basis. -/
noncomputable def localizedCrossGramBound {w : Set H} (b : HilbertBasis w ℂ H)
    (R S P : H →L[ℂ] H) : ℝ :=
  Real.sqrt (∑' i : w, ‖(P * R) (b i)‖ ^ 2) *
    Real.sqrt (∑' i : w, ‖(P * S) (b i)‖ ^ 2)

/-- A strong resolution by self-adjoint idempotents identifies the sum of the matched
output-slice products with the global mixed Gram operator. The summability hypothesis
uses Hilbert–Schmidt norms in any common Hilbert basis. The estimate holds for every
finite subset of slices, including the empty subset. -/
theorem hasSum_localized_cross_gram {ι : Type*} [Countable ι] {w : Set H}
    (b : HilbertBasis w ℂ H) (R S : H →L[ℂ] H) (Q : ι → H →L[ℂ] H)
    (hQ : ∀ j, IsStarProjection (Q j)) (hresolution : ∀ x : H, HasSum (fun j => Q j x) x)
    (hR : ∀ j, IsHilbertSchmidt (Q j * R)) (hS : ∀ j, IsHilbertSchmidt (Q j * S))
    (hlocal : Summable (fun j => localizedCrossGramBound b R S (Q j))) :
    ∃ L : ι → TraceClass H, (∀ j, (L j).1 = star (Q j * R) * (Q j * S)) ∧
      ∃ hT : IsTraceClass (star R * S),
        HasSum L (ofOperator (star R * S) hT) ∧
        ∀ F : Finset ι, ‖ofOperator (star R * S) hT - ∑ j ∈ F, L j‖ ≤
          ∑' j : {j // j ∉ F}, localizedCrossGramBound b R S (Q j.1) := by
  have hL (j : ι) : IsTraceClass (star (Q j * R) * (Q j * S)) :=
    isTraceClass_mul_of_isHilbertSchmidt (isHilbertSchmidt_star (hR j)) (hS j)
  let L (j : ι) : TraceClass H := ofOperator _ (hL j)
  have hbound (j : ι) : ‖L j‖ ≤ localizedCrossGramBound b R S (Q j) := by
    have hadj := (hasSum_norm_sq_apply_eq_adjoint b b
      (summable_norm_sq_apply_of_hilbertBasis w b (hR j))).tsum_eq
    have h := traceNorm_mul_le_of_isHilbertSchmidt
      (isHilbertSchmidt_star (hR j)) (hS j) (hL j) b
    change (∑' i : w, ‖(star (Q j * R)) (b i)‖ ^ 2) = _ at hadj
    rw [hadj] at h
    exact h
  have hnorm : Summable (fun j => ‖L j‖) :=
    hlocal.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hsum := hnorm.of_norm.hasSum
  let T : TraceClass H := ∑' j, L j
  let inclusion : TraceClass H →L[ℂ] (H →L[ℂ] H) :=
    ({ toFun := fun A => A.1
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : TraceClass H →ₗ[ℂ] (H →L[ℂ] H)).mkContinuous 1
      (fun A => by
        change ‖A.1‖ ≤ 1 * ‖A‖
        rw [one_mul, norm_eq_traceNorm]
        exact opNorm_le_traceNorm (isTraceClass_coe A))
  have hterm (j : ι) : (L j).1 = star R * (Q j * S) := by
    obtain ⟨hidem, hself⟩ := isStarProjection_iff'.mp (hQ j)
    change star (Q j * R) * (Q j * S) = _
    rw [star_mul, hself, mul_assoc, ← mul_assoc (Q j), hidem]
  have hoperator : T.1 = star R * S := by
    ext x
    have htrace : HasSum (fun j => (L j).1 x) (T.1 x) := by
      have h := ((ContinuousLinearMap.apply ℂ H x).comp inclusion).hasSum hsum
      change HasSum (fun j => (L j).1 x) (T.1 x) at h
      exact h
    have hstrong : HasSum (fun j => (L j).1 x) ((star R * S) x) := by
      simpa only [hterm, mul_apply_eq_comp] using
        (star R).hasSum (hresolution (S x))
    exact htrace.unique hstrong
  have hT : IsTraceClass (star R * S) := hoperator ▸ isTraceClass_coe T
  have heq : T = ofOperator (star R * S) hT := Subtype.ext hoperator
  refine ⟨L, fun _ => rfl, hT, heq ▸ hsum, ?_⟩
  intro F
  have htail : HasSum (fun j : {j // j ∉ F} => L j.1) (T - ∑ j ∈ F, L j) :=
    F.hasSum_iff_compl.mp hsum
  rw [← heq, ← htail.tsum_eq]
  exact (norm_tsum_le_tsum_norm (hnorm.subtype _)).trans
    ((hnorm.subtype _).tsum_le_tsum (fun j => hbound j.1) (hlocal.subtype _))

end TraceClass
