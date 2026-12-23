import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell CellMatrix)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev compSignature : Signature :=
  signature Arrow (fun _ => Arrow) (fun _ => Option Arrow)

private def compActual : Realization compSignature :=
  realize compSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e)

private def compErased : Realization compSignature :=
  realize compSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev compArena : Arena where
  signature := compSignature
  Law O := ∀ (g f : Arrow),
    arrowMatrix g * arrowMatrix f = ((O.readout () g f).map arrowMatrix).getD 0

private abbrev zeroCell : Cell := (0, 0, 0)
private abbrev otherCell : Cell := (1, 0, 0)

private theorem comp_rejected : ¬ compArena.Law compErased := by
  intro bad
  have h := bad (Arrow.id zeroCell) (Arrow.id zeroCell)
  rw [arrowMatrix_mul] at h
  have hEntry := congrArg (fun M : CellMatrix => M zeroCell zeroCell) h
  change ((Arrow.comp (Arrow.id zeroCell) (Arrow.id zeroCell)).map arrowMatrix).getD
    0 zeroCell zeroCell = 0 at hEntry
  simp [Arrow.comp, Arrow.id, arrowMatrix] at hEntry

private theorem comp_dependence : ObservationalDependence compSignature compActual := by
  intro role
  cases role
  refine ⟨Arrow.id zeroCell, Arrow.id zeroCell, Arrow.id otherCell, ?_⟩
  change Arrow.comp (Arrow.id zeroCell) (Arrow.id zeroCell) ≠
    Arrow.comp (Arrow.id zeroCell) (Arrow.id otherCell)
  decide +kernel

def multiplicationFamily : Registration compArena (type_of% @arrowMatrix_mul) where
  actual := compActual
  bridge := Iff.rfl
  variation := ⟨@arrowMatrix_mul, compErased, comp_rejected⟩
  sensitivity := sensitivity compArena.Law compActual compErased comp_rejected
  dependence := comp_dependence

def multiplicationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@arrowMatrix_mul) (Realization compSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices.arrowMatrix_mul.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices.multiplicationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compArena⟩
  objectArena := .source ⟨compArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compArena ⟨multiplicationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev diagonalSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => Arrow)

private def diagonalActual : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ x => Arrow.id x) (fun e => nomatch e)

private def diagonalErased : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ _ => Arrow.id zeroCell) (fun e => nomatch e)

private abbrev diagonalArena : Arena where
  signature := diagonalSignature
  Law O := Nat.card {f : Arrow // f.source = f.target} = 64 ∧
    ∀ (x : Cell), (arrowCode (O.readout () () x)).val = 65 * (cellCode x).val

private theorem diagonal_rejected : ¬ diagonalArena.Law diagonalErased := by
  intro h
  have hCode := h.2 otherCell
  change (0 : ℕ) = 65 at hCode
  exact (by decide : (0 : ℕ) ≠ 65) hCode

private theorem diagonal_dependence : ObservationalDependence diagonalSignature diagonalActual := by
  intro role
  cases role
  refine ⟨(), zeroCell, otherCell, ?_⟩
  change Arrow.id zeroCell ≠ Arrow.id otherCell
  decide +kernel

def diagonalFamily : Registration diagonalArena (type_of% @diagonal_arrow_geometry) where
  actual := diagonalActual
  bridge := Iff.rfl
  variation := ⟨@diagonal_arrow_geometry, diagonalErased, diagonal_rejected⟩
  sensitivity := sensitivity diagonalArena.Law diagonalActual diagonalErased diagonal_rejected
  dependence := diagonal_dependence

def diagonalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_arrow_geometry) (Realization diagonalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices.diagonal_arrow_geometry.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices.diagonalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨diagonalArena⟩
  objectArena := .source ⟨diagonalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source diagonalArena ⟨diagonalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize diagonalSignature (fun _ _ x => Arrow.id x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
