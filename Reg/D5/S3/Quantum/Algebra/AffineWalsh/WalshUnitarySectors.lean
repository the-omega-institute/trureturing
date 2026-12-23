import D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the actual Walsh coordinate matrix of an original-coordinate operator. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false

noncomputable section

private abbrev walshSignature : Signature :=
  signature Unit (fun _ => Matrix Cell Cell ℂ) (fun _ => Matrix Cell Cell ℂ)

private def actual : Realization walshSignature :=
  realize walshSignature (fun _ _ M => walshCoordinatesOver ℂ M) (fun e => nomatch e)

private def erased : Realization walshSignature :=
  realize walshSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := walshSignature
  Law R := ∀ M : Matrix Cell Cell ℂ,
    (M ∈ LinearMap.range (affineCoefficients ℂ) ∧ Mᴴ * M = 1) ↔
    ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
      blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
        Matrix.reindex walshSectorCoordinates walshSectorCoordinates (R.readout () () M)

private theorem erased_law : ¬ arena.Law erased := by
  intro bad
  have hOne : (1 : Matrix Cell Cell ℂ) ∈ LinearMap.range (affineCoefficients ℂ) :=
    (mem_affineUnitarySubgroup_iff (1 : Matrix.unitaryGroup Cell ℂ)).mp affineUnitarySubgroup.one_mem
  have factors := (bad 1).mp ⟨hOne, by simp⟩
  have zeroUnitary := ((walsh_unitary_factorization (0 : Matrix Cell Cell ℂ)).mpr factors).1
  simp at zeroUnitary

private theorem actual_dependence : ObservationalDependence walshSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change walshCoordinatesOver ℂ 0 ≠ walshCoordinatesOver ℂ 1
  exact fun h => zero_ne_one ((walshCoordinatesOver ℂ).injective h)

def family : Registration arena (type_of% @affine_unitary_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_unitary_factorization, erased, erased_law⟩
  sensitivity := sensitivity arena.Law actual erased erased_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_unitary_factorization) (Realization walshSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_unitary_factorization.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize walshSignature (fun _ _ M => walshCoordinatesOver ℂ M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
