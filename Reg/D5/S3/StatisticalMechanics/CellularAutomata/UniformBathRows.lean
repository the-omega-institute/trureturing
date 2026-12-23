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

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.CountReadout

open _root_.UniformBathRows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _law : Gates, State)
    (fun _ => Nat) (fun _ => State)

private def fromWord (word : BitVec 12) : Gates := fun a => word.extractLsb' (4 * a.val) 4

private def zeroState : State := ⟨0, 0, 0, fun _ => 0, 0⟩
private def coldSeed : State := ⟨0, 0, 0, fromWord 0xAAA, 0⟩
private def target : Gates := fromWord 0xE76

private def actual : Realization signature :=
  realize signature (fun _ p n => run p.1 p.2 n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => zeroState) (fun e => nomatch e)

private def advanced : Realization signature :=
  realize signature (fun _ p k => run p.1 p.2 (k + 1)) (fun e => nomatch e)

private theorem coldBath : ∀ i : Fin 16, chunk coldSeed.ring i.val = 0 := by decide +kernel
private theorem allVisited : ∀ a : Axis, ∀ j : BitVec 2, Visited coldSeed.e 16 a j := by decide +kernel
private theorem exactSix : ringWeight (run target coldSeed 16).ring = 6 := by decide +kernel
/-- The actual final ring depends on the selected trace index on the published cold run. -/
private theorem ring_time_dependence : ∀ role,
    ∃ (p : signature.Params) (x y : signature.State p),
      actual.readout role p x ≠ actual.readout role p y := by
  intro role
  cases role
  refine ⟨⟨target, coldSeed⟩, 0, 16, ?_⟩
  intro equal
  have weight := congrArg (fun st : State => ringWeight st.ring) equal
  change ringWeight 0 = ringWeight (run target coldSeed 16).ring at weight
  rw [exactSix] at weight
  exact (by decide +kernel : ringWeight 0 ≠ 6) weight

/-- The selected trace index actually changes the gates of the published cold run. -/
private theorem gate_time_dependence : ∀ role,
    ∃ (p : signature.Params) (x y : signature.State p),
      actual.readout role p x ≠ actual.readout role p y := by
  intro role
  cases role
  refine ⟨⟨target, coldSeed⟩, 0, 16, ?_⟩
  intro equal
  have dist := congrArg (fun st : State => hammingDist (gateRows coldSeed.g) (gateRows st.g)) equal
  change hammingDist (gateRows coldSeed.g) (gateRows coldSeed.g) =
    hammingDist (gateRows coldSeed.g) (gateRows (run target coldSeed 16).g) at dist
  have count := uniformBath_total_gate_flips target coldSeed 0 coldBath 16 (by decide)
  have cold := cold_ring_weight_eq_gate_flips target coldSeed rfl 16 (by decide)
  rw [← count, ← cold, exactSix] at dist
  exact (by decide +kernel : hammingDist (gateRows coldSeed.g) (gateRows coldSeed.g) ≠ 6) dist


namespace ColdRing

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (law : Gates) (st : State)
    (_cold : st.ring = 0) (n : Nat) (_hn : n ≤ 16),
    ringWeight (R.readout () ⟨law, st⟩ n).ring =
      ∑ k ∈ Finset.range n,
        hammingDist (gateRows (run law st k).g) (gateRows (run law st (k + 1)).g)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have sumZero := h target coldSeed rfl 16 (by decide)
  have sumWeight := cold_ring_weight_eq_gate_flips target coldSeed rfl 16 (by decide)
  change ringWeight 0 = _ at sumZero
  rw [← sumWeight, exactSix] at sumZero
  exact (by decide +kernel : ringWeight 0 ≠ 6) sumZero

def family : Registration arena (type_of% cold_ring_weight_eq_gate_flips) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cold_ring_weight_eq_gate_flips, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := ring_time_dependence

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      cold_ring_weight_eq_gate_flips (Realization signature) Unit Unit where
  unitName := `UniformBathRows.cold_ring_weight_eq_gate_flips.__information_unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.CountReadout.ColdRing.family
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
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColdRing

namespace Endpoint

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (law : Gates) (st : State) (bath : BitVec 3)
    (_fresh : ∀ i : Fin 16, chunk st.ring i.val = bath) (n : Nat) (_hn : n ≤ 16),
    (∑ k ∈ Finset.range n,
      hammingDist (gateRows (run law st k).g) (gateRows (run law st (k + 1)).g)) =
      hammingDist (gateRows st.g) (gateRows (R.readout () ⟨law, st⟩ n).g)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have observation := h target coldSeed 0 coldBath 0 (by decide)
  change (∑ k ∈ Finset.range 0,
    hammingDist (gateRows (run target coldSeed k).g)
      (gateRows (run target coldSeed (k + 1)).g)) =
      hammingDist (gateRows coldSeed.g) (gateRows zeroState.g) at observation
  exact (by decide +kernel : (0 : Nat) ≠
    hammingDist (gateRows coldSeed.g) (gateRows zeroState.g)) (by simpa using observation)

def family : Registration arena (type_of% uniformBath_total_gate_flips) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniformBath_total_gate_flips, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := gate_time_dependence

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      uniformBath_total_gate_flips (Realization signature) Unit Unit where
  unitName := `UniformBathRows.uniformBath_total_gate_flips.__information_unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.CountReadout.Endpoint.family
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
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint

namespace AllRows

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (law : Gates) (st : State) (bath : BitVec 3)
    (_fresh : ∀ i : Fin 16, chunk st.ring i.val = bath) (n : Nat) (_hn : n ≤ 16)
    (_hAll : ∀ a : Axis, ∀ j : BitVec 2, Visited st.e n a j),
    (∑ k ∈ Finset.range n,
      hammingDist (gateRows (R.readout () ⟨law, st⟩ k).g)
        (gateRows (run law st (k + 1)).g)) =
      hammingDist (gateRows st.g) (fun r : Row => gateRows law r ^^^ lane bath r.1)

private theorem advanced_fails : ¬ arena.Law advanced := by
  intro h
  have observation := h target coldSeed 0 coldBath 16 (by decide) allVisited
  change (∑ k ∈ Finset.range 16,
    hammingDist (gateRows (run target coldSeed (k + 1)).g)
      (gateRows (run target coldSeed (k + 1)).g)) =
      hammingDist (gateRows coldSeed.g) (fun r : Row => gateRows target r ^^^ lane 0 r.1)
      at observation
  exact (by decide +kernel : (0 : Nat) ≠
    hammingDist (gateRows coldSeed.g) (fun r : Row => gateRows target r ^^^ lane 0 r.1))
      (by simpa using observation)

def family : Registration arena (type_of% uniformBath_total_gate_flips_of_all_rows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniformBath_total_gate_flips_of_all_rows, advanced, advanced_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual advanced advanced_fails
  dependence := gate_time_dependence

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      uniformBath_total_gate_flips_of_all_rows (Realization signature) Unit Unit where
  unitName := `UniformBathRows.uniformBath_total_gate_flips_of_all_rows.__information_unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.CountReadout.AllRows.family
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
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllRows

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows.CountReadout
