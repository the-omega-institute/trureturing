import D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout

open _root_.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Function LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

private abbrev signature : Signature where
  Params := Σ S : Type u, Σ O : Type v, Σ _ : S → S, Σ _ : S → O, Nat
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Multiset p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p start => ensemble p.2.2.1 p.2.2.2.1 p.2.2.2.2 start)
    (fun e => nomatch e)

private def erased : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {S : Type u} {O : Type v} (advance : S → S) (observe : S → O)
    (period : Nat) (start : S) (_returns : (advance^[period]) start = start) (width : Nat),
    orbitTrace advance (ensemble advance observe period) width start =
      List.replicate width (R.readout () ⟨S, O, advance, observe, period⟩ start)

private def observeBool : ULift.{u} Bool → ULift.{v} Bool := fun x => ⟨x.down⟩

private theorem erased_fails : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  have law := h id observeBool 1 ⟨false⟩ rfl 1
  change [({(⟨false⟩ : ULift.{v} Bool)} : Multiset (ULift.{v} Bool))] =
    [(0 : Multiset (ULift.{v} Bool))] at law
  have counts := congrArg Multiset.card (List.cons.inj law).1
  simp at counts

private theorem actual_dependence : ObservationalDependence signature.{u,v} actual.{u,v} := by
  intro role
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, id, observeBool, 1⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  intro h
  change ({(⟨false⟩ : ULift.{v} Bool)} : Multiset (ULift.{v} Bool)) = {⟨true⟩} at h
  exact (by decide : false ≠ true) (congrArg ULift.down (Multiset.singleton_inj.mp h))

private theorem readout_sensitivity : Sensitivity arena.{u,v} actual.{u,v} := by
  constructor
  · intro i
    refine ⟨erased, ?_, rfl, erased_fails⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

def family : Registration arena.{u,v} (type_of% @ensemble_trace_constant.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ensemble_trace_constant.{u,v}, erased, erased_fails⟩
  sensitivity := readout_sensitivity
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ensemble_trace_constant.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.ensemble_trace_constant.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
