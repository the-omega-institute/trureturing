import D5.S3.Quantum.Routing.GroupValuedQuery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a leaf, of the workspace and of the state in the statements on
reversible routing with group-valued registers. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Routing.GroupValuedQuery

open _root_.D5.S3.Quantum.Routing.GroupValuedQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Computability.ReversibleRouting

noncomputable section

universe u v

/-- The group with one element. -/
private abbrev trivialGroup : Omega.AddGroup PUnit.{u + 1} :=
  ⟨fun _ => ⟨⟩, fun _ _ => ⟨⟩, fun _ => ⟨⟩⟩

private theorem trivial_laws : trivialGroup.{u}.Laws :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private abbrev entries : Address 0 → PUnit.{u + 1} := fun _ => ⟨⟩

/-- The state with the empty address, the wire `b` and the only register value. -/
private abbrev basis (b : Bool) : State PUnit.{u + 1} 0 := ⟨(), b, ⟨⟩⟩

namespace AddressedLeaf

private abbrev sig : Signature :=
  signature (Σ n : Nat, Σ _ : Address n, Bool) (fun p => Address p.1) (fun _ => Bool)

private def actual : Realization sig :=
  realize sig (fun _ p i => leaf p.1 (route p.1 p.2.1 (clean p.1 p.2.2)) i) (fun e => nomatch e)

/-- Every leaf is set. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Nat) (a : Address n) (e : Bool),
    leaf n (route n a (clean n e)) a = e ∧
      ∀ i : Address n, ¬ i = a → (R.readout () ⟨n, a, e⟩ i : Bool) = false

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch (h 1 (false, ()) true).2 (true, ()) (fun e => nomatch congrArg Prod.fst e)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨⟨1, (false, ()), true⟩, (false, ()), (true, ()), fun h => nomatch h⟩

def source : Registration arena (type_of% @route_reaches_addressed_leaf) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@route_reaches_addressed_leaf, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@route_reaches_addressed_leaf) (Realization sig) Unit Unit where
  unitName := .str ``route_reaches_addressed_leaf "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p i => leaf p.1 (route p.1 p.2.1 (clean p.1 p.2.2)) i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Routing.GroupValuedQuery
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AddressedLeaf

namespace Effect

private abbrev sig : Signature :=
  signature Nat (fun n => Wires n) (fun n => Wires n)

private def actual : Realization sig :=
  realize sig (fun _ _ w => w) (fun e => nomatch e)

/-- Every workspace is replaced by the clear one. -/
private def rejected : Realization sig :=
  realize sig (fun _ n _ => clean n false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type u} (G : Omega.AddGroup A) (_ : G.Laws) {n : Nat} (D : Address n → A)
    (a : Address n) (r : A),
    (∀ w : Wires n, query G D ⟨a, w, r⟩ =
        ⟨a, R.readout () n w, G.add r (readAmount G n D (route n a w))⟩) ∧
      query G D ⟨a, clean n true, r⟩ = ⟨a, clean n true, G.add r (D a)⟩ ∧
      query G D ⟨a, clean n false, r⟩ = ⟨a, clean n false, r⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  nomatch show true = false from
    congrArg State.wires ((h trivialGroup.{u} trivial_laws entries () ⟨⟩).1 true)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨0, false, true, fun h => nomatch (show false = true from h)⟩

def source : Registration arena.{u} (type_of% @query_effect.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@query_effect.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@query_effect.{u}) (Realization sig) Unit Unit where
  unitName := .str ``query_effect "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ w => w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Routing.GroupValuedQuery
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Effect

namespace Reversible

private abbrev sig : Signature :=
  signature (Σ _ : Type u, Nat) (fun p => State p.1 p.2) (fun p => State p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every state is replaced by one with a clear workspace. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ p s => ⟨s.address, clean p.2 false, s.register⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} (G : Omega.AddGroup A) (_ : G.Laws) {n : Nat} (D : Address n → A)
    (s : State A n), unquery G D (query G D s) = R.readout () ⟨A, n⟩ s ∧
      query G D (unquery G D s) = s

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  nomatch show true = false from
    congrArg State.wires (h trivialGroup.{u} trivial_laws entries (basis true)).1

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨⟨PUnit, 0⟩, basis false, basis true,
    fun h => nomatch show false = true from congrArg State.wires h⟩

def source : Registration arena.{u} (type_of% @query_reversible.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@query_reversible.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@query_reversible.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``query_reversible "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ s => s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Routing.GroupValuedQuery
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reversible

namespace Amplitudes

private abbrev sig : Signature :=
  signature (Σ _ : Type u, Nat) (fun p => State p.1 p.2) (fun p => State p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every state is replaced by one with a clear workspace. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ p s => ⟨s.address, clean p.2 false, s.register⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {K : Type v} (G : Omega.AddGroup A) (_ : G.Laws) {n : Nat}
    (D : Address n → A) (psi : State A n → K),
    (∀ s, unqueryAmplitude G D (queryAmplitude G D psi) s = psi (R.readout () ⟨A, n⟩ s)) ∧
      (∀ s, queryAmplitude G D (unqueryAmplitude G D psi) s = psi s) ∧
      (∀ (a : Address n) (r : A), queryAmplitude G D psi ⟨a, clean n true, r⟩ =
        psi ⟨a, clean n true, G.sub r (D a)⟩) ∧
      ∀ z : K, (∀ (a : Address n) (w : Wires n) (r : A), ¬ w = clean n true →
          psi ⟨a, w, r⟩ = z) →
        ∀ (a : Address n) (w : Wires n) (r : A), ¬ w = clean n true →
          queryAmplitude G D psi ⟨a, w, r⟩ = z

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  nomatch show true = false from congrArg ULift.down ((h (K := ULift.{v} Bool) trivialGroup.{u}
    trivial_laws entries (fun s => ⟨(s.wires : Bool)⟩)).1 (basis true))

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨⟨PUnit, 0⟩, basis false, basis true,
    fun h => nomatch show false = true from congrArg State.wires h⟩

def source : Registration arena.{u, v} (type_of% @amplitude_action.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@amplitude_action.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@amplitude_action.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``amplitude_action "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ s => s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Routing.GroupValuedQuery
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg",
        "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Amplitudes

end

end Reg.D5.S3.Quantum.Routing.GroupValuedQuery
