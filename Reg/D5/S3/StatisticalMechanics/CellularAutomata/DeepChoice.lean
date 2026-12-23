import D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice (choose unbalanced_independence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private def parity (w : BitVec 3) : Bool := decide (w.cpopNatRec 3 0 % 2 = 1)

private abbrev choiceSignature : Signature :=
  signature (Σ _shell : BitVec 3, BitVec 3) (fun _ => List (BitVec 9)) (fun _ => Bool)

private def actual : Realization choiceSignature :=
  realize choiceSignature (fun _ p xs => choose p.1 p.2 xs) (fun e => nomatch e)

private def rejected : Realization choiceSignature :=
  realize choiceSignature (fun _ _ xs => xs.isEmpty) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := choiceSignature
  Law O := ∀ (shell environment : BitVec 3), parity shell ≠ parity environment →
    ∀ xs ys : List (BitVec 9), O.readout () ⟨shell, environment⟩ xs = O.readout () ⟨shell, environment⟩ ys

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have diff : parity 5 ≠ parity 1 := by decide +kernel
  exact (by decide : true ≠ false) (h 5 1 diff [] [0])

private theorem actual_dependence : ObservationalDependence choiceSignature actual := by
  intro i
  cases i
  exact ⟨⟨5, 5⟩, [42], [43], by decide +kernel⟩

def family : Registration arena (type_of% unbalanced_independence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbalanced_independence, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    unbalanced_independence (Realization choiceSignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.unbalanced_independence.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize choiceSignature (fun _ p xs => choose p.1 p.2 xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
