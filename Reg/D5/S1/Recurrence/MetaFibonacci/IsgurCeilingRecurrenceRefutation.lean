import D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Whole-sequence readout for the signed integer recurrence identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation

open _root_.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ n => ceiling n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℤ, R.readout () () n = rhs terms 0 (R.readout () ()) n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 0
  change (1 : ℤ) = 4 at hbad
  omega

def family : Registration arena (type_of% @ceiling_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ceiling_recurrence, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    cases i
    exact ⟨(), 1, 3, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ceiling_recurrence) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation.ceiling_recurrence.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => ceiling n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation
