import D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification

open _root_.Trureturing.OpenProblems.FinchConjecture23CaptureOffset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℤ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ k => if k = 2 then 9 else 6) (fun e => nomatch e)

abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 6) (fun e => nomatch e)

/-- The complete mathematical statement is retained, including existence of every
source and all hypotheses, capture/preperiod leastness, and the integer offset.
Only the original right-hand offset expression is observed. -/
abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ k : ℕ, 2 ≤ k → ∃ x : ℕ → ZMod 3, IsSourceSequence k x) ∧
    (∀ k : ℕ, ∀ x : ℕ → ZMod 3,
      2 ≤ k → IsSourceSequence k x →
      HasLeastEventualPeriod x 4 →
      ∃ z : ℕ, ∃ μ : ℕ,
        IsCapturePoint k x z ∧ IsPreperiod x μ ∧
        (z : ℤ) - (μ : ℤ) = R.readout () () k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply _root_.Trureturing.OpenProblems.FinchConjecture23CaptureOffset.result
  exact ⟨h.1, fun k x hk hx _ hp => h.2 k x hk hx hp⟩

/-- The actual offset observation distinguishes the two mathematically present
branches. This is not a constant truth observation or a proof-dependent readout. -/
private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 2, 3, ?_⟩
  change (if (2 : ℕ) = 2 then (9 : ℤ) else 6) ≠
    (if (3 : ℕ) = 2 then (9 : ℤ) else 6)
  decide

def family : Registration arena
    (type_of% (@_root_.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification.result)) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨_root_.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification.result,
      rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity
      arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification.result)
    (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification.result.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ k => if k = 2 then 9 else 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification
