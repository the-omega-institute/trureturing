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


private theorem sensitivity_of_rejection (law : Realization signature.{u,v} → Prop)
    (rejected : Realization signature.{u,v}) (h : ¬ law rejected) :
    Sensitivity ⟨signature.{u,v}, law⟩ actual.{u,v} := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, h⟩
    · intro j hne
      exact (hne (Subsingleton.elim j i)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private abbrev phaseArena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {S : Type u} {O : Type v} (advance : S → S) (observe : S → O)
    (period : Nat) (start : S) (_returns : (advance^[period]) start = start) (phase : Nat),
    R.readout () ⟨S, O, advance, observe, period⟩ ((advance^[phase]) start) =
      ensemble advance observe period start

private theorem phase_erasure_rejected : ¬ phaseArena.{u,v}.Law erased := by
  intro bad
  have h := bad id observeBool 1 ⟨false⟩ rfl 0
  change (0 : Multiset (ULift.{v} Bool)) = {⟨false⟩} at h
  have hCard := congrArg Multiset.card h
  simp at hCard

def phaseFamily : Registration phaseArena.{u,v} (type_of% @ensemble_at_iterate.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ensemble_at_iterate.{u,v}, erased, phase_erasure_rejected⟩
  sensitivity := sensitivity_of_rejection phaseArena.Law erased phase_erasure_rejected
  dependence := actual_dependence

def phaseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ensemble_at_iterate.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.ensemble_at_iterate.audit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseFamily⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

private def pointwise : Realization signature.{u,v} :=
  realize signature (fun _ p start => {p.2.2.2.1 start}) (fun e => nomatch e)

private abbrev tickArena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {S : Type u} {O : Type v} [DecidableEq O] (advance : S → S) (observe : S → O)
    (period : Nat) (start : S) (_returns : (advance^[period]) start = start) (width : Nat),
    ((orbitTrace advance (R.readout () ⟨S, O, advance, observe, period⟩) width start).destutter
      (· ≠ ·)).length - 1 = 0

private theorem pointwise_tick_rejected : ¬ tickArena.{u,v}.Law pointwise := by
  intro bad
  let toggle : ULift.{u} Bool → ULift.{u} Bool := fun x => ⟨!x.down⟩
  have h := bad toggle observeBool 2 ⟨false⟩ rfl 2
  change (([{⟨false⟩}, {⟨true⟩}] : List (Multiset (ULift.{v} Bool))).destutter
    (· ≠ ·)).length - 1 = 0 at h
  revert h
  decide +kernel

def tickFamily : Registration tickArena.{u,v} (type_of% @ensemble_tick_count_zero.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ensemble_tick_count_zero.{u,v}, pointwise, pointwise_tick_rejected⟩
  sensitivity := sensitivity_of_rejection tickArena.Law pointwise pointwise_tick_rejected
  dependence := actual_dependence

def tickAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ensemble_tick_count_zero.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.ensemble_tick_count_zero.audit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout.tickFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tickArena⟩
  objectArena := .source ⟨tickArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tickArena ⟨tickFamily⟩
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
    coordinates := #[0, 1, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
