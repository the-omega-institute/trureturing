import D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows

open _root_.UniformBathRows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _law : Gates, State)
    (fun _ => Nat) (fun _ => State)

private def zeroLaw : Gates := fun _ => 0

private def zeroState : State := ⟨0, 0, 0, zeroLaw, 0⟩

private def oneGateState : State := { zeroState with g := fun _ => 15 }

private def actual : Realization signature :=
  realize signature (fun _ p n => run p.1 p.2 n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => zeroState) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (law : Gates) (st : State) (bath : BitVec 3)
    (_hBath : ∀ i : Fin 16, chunk st.ring i.val = bath)
    (n : Nat) (_hn : n ≤ 16) (a : Axis) (j : BitVec 2),
    bitAt ((R.readout () ⟨law, st⟩ n).g a) j =
      if Visited st.e n a j then bitAt (law a) j ^^^ lane bath a
      else bitAt (st.g a) j

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have fresh : ∀ i : Fin 16, chunk oneGateState.ring i.val = 0 := by decide +kernel
  have row := h zeroLaw oneGateState 0 fresh 0 (by decide) 0 0
  have bad : bitAt (zeroState.g 0) 0 ≠
      (if Visited oneGateState.e 0 0 0 then bitAt (zeroLaw 0) 0 ^^^ lane 0 0
        else bitAt (oneGateState.g 0) 0) := by decide +kernel
  exact bad row

def family : Registration arena (type_of% uniformBath_row) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniformBath_row, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨zeroLaw, zeroState⟩, 0, 1, ?_⟩
    intro equal
    have incompatible : (0 : BitVec 3) = 3 := congrArg State.e equal
    exact (by decide : (0 : BitVec 3) ≠ 3) incompatible

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      uniformBath_row (Realization signature) Unit Unit where
  unitName := `UniformBathRows.uniformBath_row.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => run p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit


namespace InverseReadout

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Gates (fun _ => State) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ law => step law) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => zeroState) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (law : Gates) (st : State),
    let forward := R.readout () law
    undo law (forward st) = st ∧ forward (undo law st) = st

private theorem states_distinct : zeroState ≠ oneGateState := by
  intro equality
  have same : (0 : BitVec 4) = 15 :=
    congrArg (fun st : State => st.g 0) equality
  exact (by decide : (0 : BitVec 4) ≠ 15) same

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have first := (law zeroLaw zeroState).1
  have second := (law zeroLaw oneGateState).1
  exact states_distinct (first.symm.trans second)

def family : Registration arena (type_of% reversible_step) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reversible_step, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨zeroLaw, zeroState, oneGateState, ?_⟩
    intro same
    have first := (reversible_step zeroLaw zeroState).1
    have second := (reversible_step zeroLaw oneGateState).1
    exact states_distinct (first.symm.trans ((congrArg (undo zeroLaw) same).trans second))

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      reversible_step (Realization signature) Unit Unit where
  unitName := `UniformBathRows.reversible_step.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.InverseReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ law => step law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseReadout

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows
