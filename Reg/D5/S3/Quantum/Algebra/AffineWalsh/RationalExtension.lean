import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The determinant of the added rational matrix is the observed readout. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped Matrix

set_option autoImplicit false

noncomputable section

private abbrev determinantSignature : Signature :=
  signature Unit (fun _ => CellMatrix) (fun _ => ℚ)

private def actual : Realization determinantSignature :=
  realize determinantSignature (fun _ _ R => R.det) (fun e => nomatch e)

private theorem actual_readout (R : CellMatrix) : actual.readout () () R = R.det := rfl

private def rejected : Realization determinantSignature :=
  realize determinantSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := determinantSignature
  Law O := ∀ (h : Cell), FullSupport h →
    Algebra.adjoin ℚ forwardGenerators ≠ ⊤ ∧
      ∃ R : CellMatrix, Rᵀ * R = 1 ∧ O.readout () () R = 1 ∧
        walshBasisMatrixᵀ * R * walshBasisMatrix = quarterTurn h ∧
        Algebra.adjoin ℚ (insert R forwardGenerators) = ⊤

private theorem rejected_law : ¬ arena.Law rejected := by
  intro bad
  have h : FullSupport (1, 1, 1) := ⟨by decide, by decide, by decide⟩
  obtain ⟨R, _, hz, _, _⟩ := (bad _ h).2
  exact zero_ne_one (show (0 : ℚ) = 1 from hz)

private theorem determinant_dependence : ObservationalDependence determinantSignature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  simpa only [actual_readout, Matrix.det_zero, Matrix.det_one] using (zero_ne_one : (0 : ℚ) ≠ 1)

def family : Registration arena (type_of% @rational_quarter_turn_extension) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_quarter_turn_extension, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := determinant_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_quarter_turn_extension) (Realization determinantSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.rational_quarter_turn_extension.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature (fun _ _ R => R.det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
