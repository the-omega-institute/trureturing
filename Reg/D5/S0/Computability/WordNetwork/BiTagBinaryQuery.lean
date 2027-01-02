import D5.S0.Computability.WordNetwork.BiTagBinaryQuery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagBinaryQuery

open _root_.D5.S0.Computability.WordNetwork.BiTagBinaryQuery
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (query)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Nat.Partrec (Code)

noncomputable section

namespace Evaluation

private abbrev sig : Signature :=
  signature Code (fun _ => Nat) (fun _ => Part Nat)

private def actual : Realization sig :=
  realize sig (fun _ p n => (Code.ofNatCode (query (applyArgument p n) 0)).eval 0)
    (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (p : Code) (n : Nat), O.readout () p n = p.eval n

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law Code.id 0
  change (Part.none : Part Nat) = Code.id.eval 0 at bad
  rw [Code.eval_id] at bad
  exact Part.none_ne_some 0 bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨Code.id, 0, 1, ?_⟩
  change (Code.ofNatCode (query (applyArgument Code.id 0) 0)).eval 0 ≠
    (Code.ofNatCode (query (applyArgument Code.id 1) 0)).eval 0
  rw [exact_application, exact_application, Code.eval_id, Code.eval_id]
  intro same
  have member : 0 ∈ Part.some (1 : Nat) := by rw [← same]; exact Part.mem_some _
  cases Part.mem_some_iff.mp member

def family : Registration arena (type_of% @exact_application) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_application, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_application) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagBinaryQuery.exact_application.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagBinaryQuery.Evaluation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p n => (Code.ofNatCode (query (applyArgument p n) 0)).eval 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagBinaryQuery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Evaluation

namespace Depth

private abbrev sig : Signature :=
  signature Code (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ p n => depth (applyArgument p n)) (fun e => nomatch e)

private def inflated : Realization sig :=
  realize sig (fun _ _ _ => 100) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (p : Code) (n : Nat),
    O.readout () p n ≤ max (depth p) (6 + Nat.clog 2 n.bits.length) + 1

private theorem inflated_fails : ¬ arena.Law inflated := by
  intro law
  have bad := law .zero 0
  have impossible : ¬ (100 ≤ max (depth .zero) (6 + Nat.clog 2 (0 : Nat).bits.length) + 1) :=
    by decide
  exact impossible bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨.zero, 0, 1, ?_⟩
  change depth (applyArgument .zero 0) ≠ depth (applyArgument .zero 1)
  decide

def family : Registration arena (type_of% @application_depth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@application_depth, inflated, inflated_fails⟩
  sensitivity := sensitivity arena.Law actual inflated inflated_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@application_depth) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagBinaryQuery.application_depth.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagBinaryQuery.Depth.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p n => depth (applyArgument p n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagBinaryQuery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Depth

end

end Reg.D5.S0.Computability.WordNetwork.BiTagBinaryQuery
