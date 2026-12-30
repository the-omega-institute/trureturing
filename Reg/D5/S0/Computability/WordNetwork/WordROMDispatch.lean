import D5.S0.Computability.WordNetwork.WordROMDispatch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.WordROMDispatch

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.WordROMDispatch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Input := Nat × Word × Word × Word × Word

private abbrev sig : Signature :=
  signature Unit (fun _ => Input) (fun _ => Part (List Nat))

private def actual : Realization sig :=
  realize sig (fun _ _ (states, state, scanned, next, tag) =>
    dispatch.eval [states, state.val, scanned.val, next.val, tag.val]) (fun e => nomatch e)

private def absent : Realization sig :=
  realize sig (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (states : Nat) (state scanned next tag : Word),
    O.readout () () (states, state, scanned, next, tag) =
      Part.some (if state.val < states then
        if scanned.val < 4 then actionWords (Instruction.ofWords (states := states) (next, tag))
        else [2]
      else [1])

private theorem absent_fails : ¬ arena.Law absent := by
  intro law
  have bad := law 0 0 0 0 0
  change Part.none = Part.some [1] at bad
  exact Part.none_ne_some _ bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨(), (0, 0, 0, 0, 0), (1, 0, 0, 0, 13), ?_⟩
  simp only [actual, realize, dispatch_eval]
  change Part.some [1] ≠ Part.some [5]
  intro h
  have h' : [1] = [5] := Part.some_inj.mp h
  cases h'

def family : Registration arena (type_of% @dispatch_eval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dispatch_eval, absent, absent_fails⟩
  sensitivity := sensitivity arena.Law actual absent absent_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dispatch_eval) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.WordROMDispatch.dispatch_eval.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.WordROMDispatch.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.WordROMDispatch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Computability.WordNetwork.WordROMDispatch
