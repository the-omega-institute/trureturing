import D5.S1.Recurrence.DingDualIndicator.ResidueModel
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The readout is the dimension of the full lifted residue state space. -/

noncomputable section

namespace Reg.D5.S1.Recurrence.DingDualIndicator.ResidueModel

open _root_.D5.S1.Recurrence.DingDualIndicator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ r => Module.finrank ℚ (StateSpace r)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ, R.readout () () r = r ^ 2 + 4 * r + 2

private abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0
  change (0 : ℕ) = 0 ^ 2 + 4 * 0 + 2 at hzero
  norm_num at hzero

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Module.finrank ℚ (StateSpace 0) ≠ Module.finrank ℚ (StateSpace 1)
  rw [finrank_stateSpace 0, finrank_stateSpace 1]
  decide

def family : Registration arena (type_of% (@finrank_stateSpace)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finrank_stateSpace, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@finrank_stateSpace) (Realization signature) Type Unit where
  unitName := `D5.S1.Recurrence.DingDualIndicator.finrank_stateSpace.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.DingDualIndicator.ResidueModel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ r => Module.finrank ℚ (StateSpace r)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.DingDualIndicator.ResidueModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.DingDualIndicator.ResidueModel
