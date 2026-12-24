import D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Rule110PeriodicColumns (next scalarStep)
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat
    (fun n => Fin (n + 1)) (fun n => Fin (n + 1))

private def actual : Realization signature :=
  realize signature (fun _ _ i => next i) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Nat} (source : Fin (n + 1) → Bool) (start : Fin (n + 1)),
    let successor := fun (i : Fin (n + 1)) => R.readout () n i
    scalarStep source start = false →
    scalarStep source (successor start) = true →
    scalarStep source (successor (successor start)) = false →
    scalarStep source (successor (successor (successor start))) = true →
    scalarStep source (successor (successor (successor (successor start)))) = false →
    False

private def strideTwo : Realization signature :=
  realize signature (fun _ _ i => next (next i)) (fun e => nomatch e)

private theorem strideTwo_fails : ¬ arena.Law strideTwo := by
  intro law
  let source : Fin 5 → Bool := fun i => i == 0
  exact law source 3 (by decide) (by decide) (by decide) (by decide) (by decide)

def family : Registration arena (type_of% @no_alternating_zero_ended_block) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_alternating_zero_ended_block, strideTwo, strideTwo_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual strideTwo strideTwo_fails
  dependence := by
    intro role
    cases role
    exact ⟨1, 0, 1, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@no_alternating_zero_ended_block) (Realization signature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock.no_alternating_zero_ended_block.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => next i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock
