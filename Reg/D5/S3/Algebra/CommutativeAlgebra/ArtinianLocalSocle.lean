import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! Observation of the multiplication in the Artinian local socle criterion. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle

open _root_.D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev Parameters := Σ R : Type u, Σ _ : CommRing R, R

private abbrev productSignature := signature Parameters.{u} (fun p => p.1) (fun p => p.1)

private def observedProduct (p : Parameters.{u}) (b : p.1) : p.1 :=
  letI := p.2.1
  b * p.2.2

private def productActual : Realization productSignature.{u} :=
  realize productSignature (fun _ p b => observedProduct p b) (fun e => nomatch e)

private def productRejected : Realization productSignature.{u} :=
  realize productSignature (fun _ p _ => letI := p.2.1; (0 : p.1)) (fun e => nomatch e)

private abbrev criterionArena : Arena where
  signature := productSignature.{u}
  Law obs := ∀ {R : Type u} [inst : CommRing R] [IsLocalRing R] [IsArtinianRing R],
    Module.Injective R R ↔
      ∀ h : R, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal R, a * h = 0) →
        ∀ z : R, (∀ a ∈ IsLocalRing.maximalIdeal R, a * z = 0) →
          ∃ b : R, obs.readout () ⟨R, inst, h⟩ b = z

private abbrev TestField := ULift.{u} ℚ

private theorem criterion_rejected : ¬ criterionArena.{u}.Law productRejected := by
  intro law
  have hinj : Module.Injective TestField.{u} TestField.{u} :=
    Module.injective_of_isSemisimpleRing TestField.{u} TestField.{u}
  have hann : ∀ a ∈ IsLocalRing.maximalIdeal TestField.{u}, a * 1 = 0 := by
    simp [IsLocalRing.maximalIdeal_eq_bot]
  obtain ⟨_, hzero⟩ := (law (R := TestField.{u})).mp hinj 1 one_ne_zero hann 1 hann
  exact zero_ne_one hzero

private theorem product_dependence :
    ObservationalDependence productSignature.{u} productActual := by
  intro _
  refine ⟨⟨TestField.{u}, inferInstance, 1⟩, 0, 1, ?_⟩
  simp [productActual, realize, observedProduct]

def criterionSource :
    Registration criterionArena.{u} (type_of% @injective_iff_socle_generated.{u}) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨injective_iff_socle_generated, productRejected, criterion_rejected⟩
  sensitivity := sensitivity criterionArena.Law productActual productRejected criterion_rejected
  dependence := product_dependence

def criterionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injective_iff_socle_generated.{u}) (Realization productSignature.{u}) Unit Unit where
  unitName := .str ``injective_iff_socle_generated "audit"
  realizationName := ``criterionSource
  realizationSource := none
  generated := false
  arena := .source ⟨criterionArena⟩
  objectArena := .source ⟨criterionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source criterionArena ⟨criterionSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize productSignature (fun _ p b => observedProduct p b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
