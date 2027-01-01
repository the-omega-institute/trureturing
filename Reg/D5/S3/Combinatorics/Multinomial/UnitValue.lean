import D5.S3.Combinatorics.Multinomial.UnitValue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Multinomial.UnitValue

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Multinomial.UnitValue
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

private abbrev sig : Signature :=
  signature Unit (fun _ => List Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ l => l.multinomial) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ l : List Nat,
    r.readout () () l = 1 ↔ (l.filter (· ≠ 0)).length ≤ 1

private theorem rejected_not_law : ¬ arena.Law rejected := by
  intro h
  have hz := (h []).mpr (by simp)
  change (0 : Nat) = 1 at hz
  exact Nat.zero_ne_one hz

private theorem actual_dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(), [], [1, 1], ?_⟩
  decide

def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_not_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_not_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Multinomial.UnitValue.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Multinomial.UnitValue.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ l => l.multinomial) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Multinomial.UnitValue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Multinomial.UnitValue
