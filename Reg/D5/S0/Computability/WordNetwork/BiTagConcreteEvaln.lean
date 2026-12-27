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
  have zero : boundedResult 0 0 = 0 := rfl
  have one : boundedResult 1 0 = 1 := rfl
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

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible := law 0
  change Part.none = Part.some ([0] : List Nat) at impossible
  exact Part.none_ne_some _ impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [0], [1], ?_⟩
  change concreteInterpreter.eval [0] ≠ concreteInterpreter.eval [1]
  rw [concrete_interpreter_correct, concrete_interpreter_correct]
  intro same
  change Part.some ([0] : List Nat) = Part.some [1] at same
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

end Reg.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
