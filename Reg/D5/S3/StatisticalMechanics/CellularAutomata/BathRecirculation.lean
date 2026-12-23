import D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation

open _root_.UniformBathRows _root_.BathRecirculation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private def zeroGates : Gates := fun _ => 0
private def oneGates : Gates := fun _ => 15

namespace Wrap

private abbrev sig := signature (Σ _ : Gates, State) (fun _ => Nat) (fun _ => State)

private def actual : Realization sig :=
  realize sig (fun _ p k => run p.1 p.2 k) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ p _ => p.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (law : Gates) (initial : State),
    let after := O.readout () ⟨law, initial⟩
    let prior := after 16
    let returned := outgoing (after 1).ring
    incoming prior.ring = returned ∧
    ∀ (bath : BitVec 3) (a : Axis),
      let s := slot prior.e a
      (after 17).g a ^^^ clampGates law prior.g prior.e bath a = flash s (lane (returned ^^^ bath) a)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible : (1 : BitVec 3) = 0 := (h zeroGates ⟨0, 0, 0, zeroGates, 1⟩).1
  exact (by decide : (1 : BitVec 3) ≠ 0) impossible

private theorem depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨⟨zeroGates, ⟨0, 0, 0, zeroGates, 0⟩⟩, 0, 1, ?_⟩
  intro same
  have incompatible : (0 : BitVec 3) = 3 := congrArg State.e same
  exact (by decide : (0 : BitVec 3) ≠ 3) incompatible

def family : Registration arena (type_of% first_wrap_gate_delta) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨first_wrap_gate_delta, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    first_wrap_gate_delta (Realization sig) Unit Unit where
  unitName := `BathRecirculation.first_wrap_gate_delta.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation.Wrap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Wrap

namespace Clamp

private abbrev sig :=
  signature (Σ _ : Gates, Σ _ : Gates, BitVec 3) (fun _ => BitVec 3) (fun _ => Gates)

private def actual : Realization sig :=
  realize sig (fun _ p e => clampGates p.1 p.2.1 e p.2.2) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ p _ => p.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (law g : Gates) (bath : BitVec 3),
    (∀ e : BitVec 3, O.readout () ⟨law, g, bath⟩ e = g) ↔
      ∀ (a : Axis) (j : BitVec 2), bitAt (g a) j = bitAt (law a) j ^^^ lane bath a

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible : (0 : BitVec 1) = 1 := ((h oneGates zeroGates 0).mp (fun _ => rfl)) 0 0
  exact (by decide : (0 : BitVec 1) ≠ 1) impossible

private theorem depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨⟨oneGates, zeroGates, 0⟩, 0, 7, ?_⟩
  intro same
  have incompatible : (1 : BitVec 4) = 8 := congrFun same 0
  exact (by decide : (1 : BitVec 4) ≠ 8) incompatible

def family : Registration arena (type_of% clamped_equilibrium_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨clamped_equilibrium_iff, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    clamped_equilibrium_iff (Realization sig) Unit Unit where
  unitName := `BathRecirculation.clamped_equilibrium_iff.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation.Clamp.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Clamp
end
end Reg.D5.S3.StatisticalMechanics.CellularAutomata.BathRecirculation
