import D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln

open _root_.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
open _root_.D5.S0.Computability.WordNetwork.BiTagBoundedProbe (boundedResult)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => List Nat) (fun _ => Part (List Nat))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ input => boundedBody.eval input) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ k e, R.readout () () [k, e] = Part.some [boundedResult k e]

private theorem rejected : ¬ arena.Law erased := by
  intro h
  exact Part.none_ne_some _ (h 0 0)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro r
  cases r
  refine ⟨(), [0, 0], [1, 0], ?_⟩
  change boundedBody.eval [0, 0] ≠ boundedBody.eval [1, 0]
  rw [bounded_body_correct, bounded_body_correct]
  intro same
  have zero : boundedResult 0 0 = 0 := by
    simp only [boundedResult, Nat.Partrec.Code.evaln, Option.map_none, Option.getD_none]
  have hit : Nat.Partrec.Code.evaln 1 (Nat.Partrec.Code.ofNatCode 0) 0 = some 0 := by
    simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, guard]
  have one : boundedResult 1 0 = 1 := by
    simp only [boundedResult, hit, Option.map_some, Option.getD_some]
  rw [zero, one] at same
  have impossible : ([0] : List Nat) = [1] := Part.some_injective same
  cases impossible

def family : Registration arena (type_of% @bounded_body_correct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bounded_body_correct, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_body_correct) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.bounded_body_correct.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ input => boundedBody.eval input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Universal

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ input => concreteInterpreter.eval input) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ e, R.readout () () [e] =
    List.singleton <$> (Nat.Partrec.Code.ofNatCode e).eval 0

private theorem zero_answer : (Nat.Partrec.Code.ofNatCode 0).eval 0 = Part.some 0 := by
  apply Part.eq_some_iff.mpr
  apply Nat.Partrec.Code.evaln_sound (k := 1)
  simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, Option.mem_def, guard]

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible := law 0
  change Part.none = List.singleton <$> (Nat.Partrec.Code.ofNatCode 0).eval 0 at impossible
  rw [zero_answer, Part.map_eq_map, Part.map_some] at impossible
  exact Part.none_ne_some _ impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [0], [1], ?_⟩
  change concreteInterpreter.eval [0] ≠ concreteInterpreter.eval [1]
  have one_answer : (Nat.Partrec.Code.ofNatCode 1).eval 0 = Part.some 1 := by
    apply Part.eq_some_iff.mpr
    apply Nat.Partrec.Code.evaln_sound (k := 1)
    simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, Option.mem_def, guard]
  rw [concrete_interpreter_correct, concrete_interpreter_correct]
  intro same
  simp only [zero_answer, one_answer, Part.map_eq_map, Part.map_some] at same
  cases Part.some_injective same

def family : Registration arena (type_of% @concrete_interpreter_correct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@concrete_interpreter_correct, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@concrete_interpreter_correct) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.concrete_interpreter_correct.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.Universal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ input => concreteInterpreter.eval input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Universal

end

end Reg.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
