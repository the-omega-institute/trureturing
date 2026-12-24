import D5.S3.Quantum.Algebra.AffineWalsh.DenseComplexExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseComplexExtension

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section

private abbrev State := specialUnitaryGroup Cell ℂ

private abbrev densitySignature : Signature :=
  signature Unit (fun _ => State) (fun _ => State)

private def actual : Realization densitySignature :=
  realize densitySignature (fun _ _ U => U) (fun e => nomatch e)

private def erased : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := densitySignature
  Law R :=
    (∃ U : State,
      GaussianRationalEntries U.1 ∧ DenseComplexAffineExtension (R.readout () () U)) ∧
      ¬ DenseComplexAffineExtension 1

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨⟨_, _, hdense⟩, hidentity⟩
  exact hidentity hdense

private theorem actual_dependence : ObservationalDependence densitySignature actual := by
  intro _
  obtain ⟨⟨U, _, hU⟩, hidentity⟩ :=
    gaussian_rational_unitary_affine_generates_dense
  refine ⟨(), U, 1, ?_⟩
  change U ≠ 1
  intro eq
  exact hidentity (eq ▸ hU)

def family : Registration arena (type_of% gaussian_rational_unitary_affine_generates_dense) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨gaussian_rational_unitary_affine_generates_dense, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    gaussian_rational_unitary_affine_generates_dense (Realization densitySignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.gaussian_rational_unitary_affine_generates_dense.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseComplexExtension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseComplexExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseComplexExtension
