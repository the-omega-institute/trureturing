import D5.S0.Computability.WordNetwork.HeadReadLatency
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Bind the original neighborhood and checker proofs to their actual termination observations. -/

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.HeadReadLatency

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.HeadReadLatency
open _root_.D5.S0.Rewriting.TypedSKCheckNetwork (network)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace Neighborhood

private abbrev Arguments := Σ states : Nat, Σ _ : Program states, Nat

private abbrev port : Signature :=
  signature Arguments (fun _ => Config) (fun _ => Option (Fault ⊕ Bool))

private def actual : Realization port :=
  realize port (fun _ p c => observation p.2.1 p.2.2 c) (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {states : Nat} (p : Program states) (fuel : Nat) (a b : Config),
    Agree fuel a b → O.readout () ⟨states, p, fuel⟩ a = observation p fuel b

private def decider : Program 1 :=
  ⟨by decide, 0, #v[#v[.halt false, .halt false, .halt true, .halt false]]⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  let c := initial decider [true]
  have h := law decider 1 c c ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  change none = some (Sum.inr (α := Fault) true) at h
  cases h

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  refine ⟨⟨1, decider, 1⟩, initial decider [false], initial decider [true], ?_⟩
  intro h
  change some (Sum.inr (α := Fault) false) = some (Sum.inr (α := Fault) true) at h
  cases h

def family : Registration arena (type_of% @observation_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@observation_eq, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@observation_eq) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.HeadReadLatency.observation_eq.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.HeadReadLatency.Neighborhood.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ p c => observation p.2.1 p.2.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.HeadReadLatency
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Neighborhood

namespace Checker

private abbrev port : Signature :=
  signature Nat (fun _ => Nat) (fun _ => Option (Fault ⊕ Bool))

private def actual : Realization port :=
  realize port (fun _ n fuel => observation network fuel (initial network (acceptedInput n)))
    (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ n : Nat,
    (acceptedInput n).length = n + 43 ∧ (rejectedInput n).length = n + 43 ∧
    (acceptedInput n)[n + 34]? = some false ∧ (rejectedInput n)[n + 34]? = some true ∧
    Agree (n + 34) (initial network (acceptedInput n)) (initial network (rejectedInput n)) ∧
    (∃ fuel, O.readout () n fuel = some (.inr true)) ∧
    (∃ fuel, observation network fuel (initial network (rejectedInput n)) = some (.inr false)) ∧
    (∀ fuel, fuel ≤ n + 34 →
      observation network fuel (initial network (acceptedInput n)) = none ∧
      observation network fuel (initial network (rejectedInput n)) = none)

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, _, _, ⟨_, h⟩, _, _⟩ := law 0
  change none = some (Sum.inr (α := Fault) true) at h
  cases h

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  obtain ⟨_, _, _, _, _, ⟨fuel, done⟩, _, _⟩ := checker_tail_latency 0
  refine ⟨0, 0, fuel, ?_⟩
  intro h
  change none = observation network fuel (initial network (acceptedInput 0)) at h
  rw [done] at h
  cases h

def family : Registration arena (type_of% @checker_tail_latency) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_tail_latency, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_tail_latency) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.HeadReadLatency.checker_tail_latency.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.HeadReadLatency.Checker.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port
    (fun _ n fuel => observation network fuel (initial network (acceptedInput n)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.HeadReadLatency
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Checker

end
end Reg.D5.S0.Computability.WordNetwork.HeadReadLatency
