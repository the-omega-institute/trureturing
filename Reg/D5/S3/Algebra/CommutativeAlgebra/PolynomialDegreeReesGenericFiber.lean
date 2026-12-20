import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observation of multiplication by the Rees parameter. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u

private abbrev Parameters := Σ S : Type u, Σ inst : CommRing S,
  letI := inst
  Ideal S[X]

private abbrev Rees (p : Parameters.{u}) : Type u :=
  letI := p.2.1
  degreeRees p.2.2

private abbrev multiplicationSignature := signature Parameters.{u} Rees Rees

private def observedMultiplication (p : Parameters.{u}) (a : Rees p) : Rees p :=
  letI := p.2.1
  parameter p.2.2 * a

private def actual : Realization multiplicationSignature.{u} :=
  realize multiplicationSignature (fun _ p a => observedMultiplication p a) (fun e => nomatch e)

private def rejected : Realization multiplicationSignature.{u} :=
  realize multiplicationSignature (fun _ p _ => letI := p.2.1; (0 : Rees p))
    (fun e => nomatch e)

private abbrev multiplicationArena : Arena where
  signature := multiplicationSignature.{u}
  Law R := ∀ {S : Type u} [inst : CommRing S] (I : Ideal S[X]),
    Function.Injective (fun a => R.readout () ⟨S, inst, I⟩ a)

private abbrev TestField := ULift.{u} ℚ

private abbrev testIdeal : Ideal (TestField.{u})[X] := ⊥

private theorem test_one_ne_zero : (1 : degreeRees testIdeal.{u}) ≠ 0 := by
  letI : Nontrivial (TestField.{u}[X] ⧸ testIdeal.{u}) :=
    Ideal.Quotient.nontrivial_iff.mpr bot_ne_top
  intro h
  exact (one_ne_zero : (1 : (TestField.{u}[X] ⧸ testIdeal.{u})[X]) ≠ 0)
    (congrArg Subtype.val h)

private theorem rejected_fails : ¬ multiplicationArena.{u}.Law rejected := by
  intro law
  exact test_one_ne_zero (law testIdeal (a₁ := 1) (a₂ := 0) rfl)

private theorem dependence : ObservationalDependence multiplicationSignature.{u} actual := by
  intro _
  refine ⟨⟨TestField.{u}, inferInstance, testIdeal.{u}⟩, 1, 0, ?_⟩
  intro h
  exact test_one_ne_zero (parameter_mul_injective testIdeal h)

def multiplicationSource :
    Registration multiplicationArena.{u} (type_of% @parameter_mul_injective.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨parameter_mul_injective, rejected, rejected_fails⟩
  sensitivity := sensitivity multiplicationArena.Law actual rejected rejected_fails
  dependence := dependence

def multiplicationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parameter_mul_injective.{u}) (Realization multiplicationSignature.{u}) Unit Unit where
  unitName := .str ``parameter_mul_injective "audit"
  realizationName := ``multiplicationSource
  realizationSource := none
  generated := false
  arena := .source ⟨multiplicationArena⟩
  objectArena := .source ⟨multiplicationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source multiplicationArena ⟨multiplicationSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize multiplicationSignature
    (fun _ p a => observedMultiplication p a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
