import D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read whether the rational addition gives dense real subgroup generation. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev extensionSignature : Signature :=
  signature Unit (fun _ => Matrix.specialOrthogonalGroup Cell ℚ) (fun _ => Bool)

private def actual : Realization extensionSignature :=
  realize extensionSignature (fun _ _ R => @decide (DenseAffineExtension R) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization extensionSignature :=
  realize extensionSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := extensionSignature
  Law O := (∃ R, O.readout () () R = true) ∧ ¬ DenseAffineExtension 1

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨⟨_, h⟩, _⟩
  exact Bool.noConfusion h

private theorem closure_dependence : ObservationalDependence extensionSignature actual := by
  intro i
  cases i
  obtain ⟨⟨R, hR⟩, hOne⟩ := rational_rotation_affine_generates_dense
  refine ⟨(), R, 1, ?_⟩
  simp [actual, realize, hR, hOne]

def family : Registration arena (type_of% @rational_rotation_affine_generates_dense) where
  actual := actual
  bridge := by simp [actual, realize, arena]
  variation := ⟨by simpa [actual, realize, arena] using
    rational_rotation_affine_generates_dense, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := closure_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_rotation_affine_generates_dense) (Realization extensionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.rational_rotation_affine_generates_dense.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extensionSignature (fun _ _ R => @decide (DenseAffineExtension R) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
