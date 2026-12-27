import D5.S0.Computability.WordNetwork.BiTagBoundedProbe
import D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagBoundedProbe

open Turing.ToPartrec
open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagBoundedProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Code) (fun _ => Code)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Code.zero) (fun e => nomatch e)

namespace Probe

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => probe c) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {body : Code}, ComputesBounded body →
    BiTagUniversalSearch.ProbeSpec (R.readout () () body)

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have bad := law BiTagConcreteEvaln.bounded_body_correct 0 0
  change Code.zero.eval [0, 0] = Part.some
    (match Nat.Partrec.Code.evaln 0 (Nat.Partrec.Code.ofNatCode 0) 0 with
    | none => [1, 1, 0]
    | some y => [0, y]) at bad
  have impossible : Part.some [0] = Part.some ([1, 1, 0] : List Nat) := by
    simpa only [Code.zero_eval, Part.pure_eq_some, Nat.Partrec.Code.evaln] using bad
  cases Part.some_injective impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), Code.zero', Code.succ, ?_⟩
  change probe Code.zero' ≠ probe Code.succ
  decide

def family : Registration arena (type_of% @probe_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@probe_spec, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@probe_spec) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagBoundedProbe.probe_spec.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagBoundedProbe.Probe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => probe c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagBoundedProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Probe

namespace Interpreter

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => interpreter c) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {body : Code}, ComputesBounded body →
    BiTagUniversalSource.Universal (R.readout () () body)

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have bad := law BiTagConcreteEvaln.bounded_body_correct 1
  have answer : (Nat.Partrec.Code.ofNatCode 1).eval 0 = Part.some 1 := by
    apply Part.eq_some_iff.mpr
    apply Nat.Partrec.Code.evaln_sound (k := 1)
    simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, Option.mem_def, guard]
  change Code.zero.eval [1] = List.singleton <$> (Nat.Partrec.Code.ofNatCode 1).eval 0 at bad
  have impossible : Part.some [0] = Part.some (List.singleton (1 : Nat)) := by
    simpa only [Code.zero_eval, Part.pure_eq_some, answer, Part.map_eq_map, Part.map_some] using bad
  cases Part.some_injective impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), Code.zero', Code.succ, ?_⟩
  change interpreter Code.zero' ≠ interpreter Code.succ
  decide

def family : Registration arena (type_of% @interpreter_correct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interpreter_correct, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@interpreter_correct) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagBoundedProbe.interpreter_correct.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagBoundedProbe.Interpreter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => interpreter c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagBoundedProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Interpreter

end

end Reg.D5.S0.Computability.WordNetwork.BiTagBoundedProbe
