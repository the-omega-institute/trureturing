import D5.S1.Recurrence.Algebraic.BarryA080100
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The natural row sum of the vertical half as a readout of the row index. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S1.Recurrence.Algebraic.BarryA080100

open _root_.D5.S1.Recurrence.Algebraic.BarryA080100
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => verticalRow n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ,
    printedRow n = 2 ^ (Nat.digits 2 n).count 0 ∧
    r.readout () () n = 2 ^ (Nat.digits 2 n).count 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : ℕ) = 2 ^ (Nat.digits 2 0).count 0 := (h 0).2
  exact (by decide : ¬ (0 : ℕ) = 2 ^ (Nat.digits 2 0).count 0) hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 2, ?_⟩
  change verticalRow 0 ≠ verticalRow 2
  rw [(result 0).2, (result 2).2]
  decide

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit := {
  unitName := `D5.S1.Recurrence.Algebraic.BarryA080100.result.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Algebraic.BarryA080100.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => verticalRow n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.BarryA080100
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S1.Recurrence.Algebraic.BarryA080100
