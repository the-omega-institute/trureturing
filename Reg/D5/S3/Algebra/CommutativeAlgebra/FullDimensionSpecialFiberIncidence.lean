import D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Ideal.Span

/-! Observation of the principal ideal defining the special fiber. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence

open _root_.D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Ideal

noncomputable section

universe u v

private abbrev RingParameters := Σ A : Type v, CommRing A

private abbrev IdealOutput (p : RingParameters.{v}) : Type v :=
  letI := p.2
  Ideal p.1

private abbrev incidenceSignature :=
  signature RingParameters.{v} (fun p => p.1) IdealOutput

private def observedIdeal (p : RingParameters.{v}) (t : p.1) : IdealOutput p :=
  letI := p.2
  Ideal.span {t}

private def actual : Realization incidenceSignature.{v} :=
  realize incidenceSignature (fun _ p t => observedIdeal p t) (fun e => nomatch e)

private def rejected : Realization incidenceSignature.{v} :=
  realize incidenceSignature (fun _ p _ => letI := p.2; (⊤ : Ideal p.1))
    (fun e => nomatch e)

private abbrev incidenceArena : Arena where
  signature := incidenceSignature.{v}
  Law obs := ∀ (k : Type u) (A : Type v) [Field k] [inst : CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (t : A) (_ : t ∈ nonZeroDivisors A)
    (P : Ideal A) (_ : P ∈ minimalPrimes A)
    (_ : ringKrullDim (A ⧸ P) = ringKrullDim A)
    (_ : ¬ IsUnit (Ideal.Quotient.mk P t)),
    ∃ Q : Ideal A, Q ∈ (obs.readout () ⟨A, inst⟩ t).minimalPrimes ∧ P ≤ Q

private theorem rejected_fails : ¬ incidenceArena.{u,v}.Law rejected := by
  intro law
  let K := ULift.{u} ℚ
  let L := ULift.{v} ℚ
  let A := Polynomial L
  let f : K →+* L := (RingHom.id ℚ).ulift
  let g : K →+* A := Polynomial.C.comp f
  let : Algebra K A := g.toAlgebra
  have hf : Function.Surjective f := fun y => ⟨⟨y.down⟩, rfl⟩
  have hg : (Polynomial.C : L →+* A).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType K A :=
    RingHom.finiteType_algebraMap.mp (hg.comp (RingHom.FiniteType.of_surjective f hf))
  let t : A := Polynomial.X
  let P : Ideal A := ⊥
  have ht : t ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero
  have hP : P ∈ minimalPrimes A := by simp [P, IsDomain.minimalPrimes_eq_singleton_bot]
  have hdim : ringKrullDim (A ⧸ P) = ringKrullDim A :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
  have hnonunit : ¬ IsUnit (Ideal.Quotient.mk P t) := by
    intro h
    exact Polynomial.not_isUnit_X (h.map (RingEquiv.quotientBot A))
  obtain ⟨Q, hQ, _⟩ := law K A t ht P hP hdim hnonunit
  have hQ' : Q ∈ (⊤ : Ideal A).minimalPrimes := hQ
  exact hQ'.isPrime.ne_top (top_unique hQ'.le)

private theorem dependence : ObservationalDependence incidenceSignature.{v} actual := by
  intro _
  refine ⟨⟨ULift.{v} ℚ, inferInstance⟩, 0, 1, ?_⟩
  change Ideal.span ({0} : Set (ULift.{v} ℚ)) ≠ Ideal.span {1}
  simp

def incidenceSource : Registration incidenceArena.{u,v}
    (type_of% @exists_minimalPrime_span_singleton_le_of_full_dimension.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_minimalPrime_span_singleton_le_of_full_dimension, rejected, rejected_fails⟩
  sensitivity := sensitivity incidenceArena.Law actual rejected rejected_fails
  dependence := dependence

def incidenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_minimalPrime_span_singleton_le_of_full_dimension.{u,v})
    (Realization incidenceSignature.{v}) Unit Unit where
  unitName := .str ``exists_minimalPrime_span_singleton_le_of_full_dimension "audit"
  realizationName := ``incidenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨incidenceArena⟩
  objectArena := .source ⟨incidenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incidenceArena ⟨incidenceSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize incidenceSignature (fun _ p t => observedIdeal p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
