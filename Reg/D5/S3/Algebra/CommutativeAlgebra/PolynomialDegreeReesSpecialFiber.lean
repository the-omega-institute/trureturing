import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observation of the specialization on presentation classes. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u

private abbrev RingParameters := Σ S : Type u, CommRing S

private abbrev PresentationPolynomial (p : RingParameters.{u}) : Type u :=
  letI := p.2
  MvPolynomial (Fin 2) p.1

private abbrev UnivariatePolynomial (p : RingParameters.{u}) : Type u :=
  letI := p.2
  p.1[X]

private abbrev specializationSignature :=
  signature RingParameters.{u} PresentationPolynomial UnivariatePolynomial

private def observedSpecialization (p : RingParameters.{u}) (q : PresentationPolynomial p) :
    UnivariatePolynomial p :=
  letI := p.2
  specializeZero q

private def actual : Realization specializationSignature.{u} :=
  realize specializationSignature (fun _ p q => observedSpecialization p q) (fun e => nomatch e)

private def rejected : Realization specializationSignature.{u} :=
  realize specializationSignature (fun _ p _ => letI := p.2; (0 : p.1[X]))
    (fun e => nomatch e)

private abbrev specializationArena : Arena where
  signature := specializationSignature.{u}
  Law R := ∀ {S : Type u} [inst : CommRing S] (I : Ideal S[X]) (q : MvPolynomial (Fin 2) S),
    specialFiberEquiv I (Ideal.Quotient.mk (fiberIdeal I) ((presentation I).rangeRestrict q)) =
      Ideal.Quotient.mk (degreeInitialIdeal I) (R.readout () ⟨S, inst⟩ q)

private abbrev TestField := ULift.{u} ℚ

private theorem rejected_fails : ¬ specializationArena.{u}.Law rejected := by
  intro law
  let I : Ideal TestField.{u}[X] := ⊥
  have hbot : degreeInitialIdeal I = ⊥ := by
    apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f = 0 := hf
    simp [hf']
  have h := (specialFiberEquiv_mk I 1).symm.trans (law I 1)
  change Ideal.Quotient.mk (degreeInitialIdeal I) (specializeZero 1) =
    Ideal.Quotient.mk (degreeInitialIdeal I) 0 at h
  rw [map_one, map_zero, hbot] at h
  exact one_ne_zero h

private theorem dependence : ObservationalDependence specializationSignature.{u} actual := by
  intro _
  refine ⟨⟨TestField.{u}, inferInstance⟩, 0, 1, ?_⟩
  change specializeZero (0 : MvPolynomial (Fin 2) TestField.{u}) ≠ specializeZero 1
  simp

def specializationSource :
    Registration specializationArena.{u} (type_of% @specialFiberEquiv_mk.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨specialFiberEquiv_mk, rejected, rejected_fails⟩
  sensitivity := sensitivity specializationArena.Law actual rejected rejected_fails
  dependence := dependence

def specializationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@specialFiberEquiv_mk.{u}) (Realization specializationSignature.{u}) Unit Unit where
  unitName := .str ``specialFiberEquiv_mk "audit"
  realizationName := ``specializationSource
  realizationSource := none
  generated := false
  arena := .source ⟨specializationArena⟩
  objectArena := .source ⟨specializationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source specializationArena ⟨specializationSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize specializationSignature
    (fun _ p q => observedSpecialization p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
