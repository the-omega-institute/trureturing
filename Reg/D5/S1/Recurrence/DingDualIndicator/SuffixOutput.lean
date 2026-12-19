import D5.S1.Recurrence.DingDualIndicator.SuffixOutput
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The readout is the dimension of the common suffix-output kernel as the exponent varies. -/

noncomputable section

namespace Reg.D5.S1.Recurrence.DingDualIndicator.SuffixOutput

open _root_.D5.S1.Recurrence.DingDualIndicator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ r => Module.finrank ℚ (outputMap r).ker) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (_hr : 1 ≤ r), R.readout () () r = r - 1

private abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hrank : (0 : ℕ) = 2 - 1 := h (r := 2) (by decide)
  norm_num at hrank

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change Module.finrank ℚ (outputMap 1).ker ≠ Module.finrank ℚ (outputMap 2).ker
  rw [finrank_ker_outputMap (r := 1) (by decide), finrank_ker_outputMap (r := 2) (by decide)]
  decide

def family : Registration arena (type_of% (@finrank_ker_outputMap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finrank_ker_outputMap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@finrank_ker_outputMap) (Realization signature) Type Unit where
  unitName := `D5.S1.Recurrence.DingDualIndicator.finrank_ker_outputMap.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.DingDualIndicator.SuffixOutput.family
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
    (fun _ _ r => Module.finrank ℚ (outputMap r).ker) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.DingDualIndicator.SuffixOutput
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.DingDualIndicator.SuffixOutput
