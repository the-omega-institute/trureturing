import D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns

open _root_.Rule110PeriodicColumns
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ width : Nat, Fin width)
    (fun parameter => BitVec parameter.1) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ parameter word => word.getLsbD parameter.2.val) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let read := fun (width : Nat) (column : Fin width) => R.readout () ⟨width, column⟩
    ∀ (n width : Nat) (column : Fin width) (seed : Fin (n + 1) → BitVec width)
      (time : Nat) (cell : Fin (n + 1)),
      read width column (Nat.repeat wordStep time seed cell) =
        Nat.repeat scalarStep time (fun j => read width column (seed j)) cell

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have impossible := law 0 1 0 (fun _ => 0) 1 0
  change true = false at impossible
  contradiction

def family : Registration arena (type_of% read_evolve) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨read_evolve, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    exact ⟨⟨1, 0⟩, 0, 1, by decide⟩

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      read_evolve (Realization signature) Unit Unit where
  unitName := `Rule110PeriodicColumns.read_evolve.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ parameter word => word.getLsbD parameter.2.val)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["value", "body", "body", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns
