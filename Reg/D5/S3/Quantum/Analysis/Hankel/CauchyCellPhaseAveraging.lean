import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
import Reg.Support.SingleDependentReadout

/-! The norm law depends on the modulated trace-class observation. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev CellTrace := TraceClass (Cell 1)

private abbrev normSignature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => CellTrace) (fun _ => CellTrace)

private def actualModulation : Realization normSignature :=
  realize normSignature (fun _ t A => modulation t A) (fun e => nomatch e)

private def zeroModulation : Realization normSignature :=
  realize normSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev normArena : Arena where
  signature := normSignature
  Law R := ∀ (t : ℝ) (A : CellTrace), ‖R.readout () t A‖ = ‖A‖

private theorem zeroModulation_rejected : ¬ normArena.Law zeroModulation := by
  intro law
  have h := law 0 (unitCellProjection 0)
  change ‖(0 : CellTrace)‖ = ‖unitCellProjection 0‖ at h
  rw [unitCellProjection_norm, norm_zero] at h
  exact zero_ne_one h

private theorem modulation_dependence :
    ObservationalDependence normSignature actualModulation := by
  intro role
  cases role
  refine ⟨0, 0, unitCellProjection 0, ?_⟩
  change modulation 0 (0 : CellTrace) ≠ modulation 0 (unitCellProjection 0)
  intro h
  have hn := congrArg Norm.norm h
  rw [modulation_norm, modulation_norm, norm_zero, unitCellProjection_norm] at hn
  exact zero_ne_one hn

def modulationNormFamily : Registration normArena (type_of% @modulation_norm) where
  actual := actualModulation
  bridge := Iff.rfl
  variation := ⟨@modulation_norm, zeroModulation, zeroModulation_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity normArena.Law actualModulation
    zeroModulation zeroModulation_rejected
  dependence := modulation_dependence

def modulationNormAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@modulation_norm) (Realization normSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.modulation_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging.modulationNormFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨modulationNormFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ t A => modulation t A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
