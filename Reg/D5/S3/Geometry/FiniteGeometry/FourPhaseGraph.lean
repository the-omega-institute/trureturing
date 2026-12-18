import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.FiniteGeometry.FourPhaseGraph

/-! Source audit for the degree of the cyclic phase graph. -/

noncomputable section
namespace Reg.D5.S3.Geometry.FiniteGeometry.FourPhaseGraph

open _root_.FourPhaseGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

abbrev Parameters := Σ I : Type u, Σ _ : DecidableEq I, Σ _ : Finite I, (I → ZMod 4)

namespace Parameters
abbrev I (p : Parameters.{u}) : Type u := p.1
abbrev decidable (p : Parameters.{u}) : DecidableEq p.I := p.2.1
abbrev finite (p : Parameters.{u}) : Finite p.I := p.2.2.1
abbrev vertex (p : Parameters.{u}) : p.I → ZMod 4 := p.2.2.2
attribute [instance] decidable finite
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := SimpleGraph (p.I → ZMod 4)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p G => Nat.card (G.neighborSet p.vertex)) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {I : Type u} [d : DecidableEq I] [f : Finite I] (x : I → ZMod 4),
    r.readout () ⟨I, d, f, x⟩ (graph I) = 2 * Nat.card I

private theorem bridge : (type_of% (@neighbor_count.{u})) ↔ arena.{u}.Law actual :=
  Iff.rfl

private abbrev sample : Parameters.{u} :=
  ⟨ULift.{u} Unit, inferInstance, inferInstance, 0⟩

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hz := @h sample.I sample.decidable sample.finite sample.vertex
  change 0 = 2 * Nat.card (ULift.{u} Unit) at hz
  simpa using hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  refine ⟨sample, graph sample.I, ⊥, ?_⟩
  change Nat.card ((graph sample.I).neighborSet sample.vertex) ≠
    Nat.card ((⊥ : SimpleGraph (sample.I → ZMod 4)).neighborSet sample.vertex)
  rw [neighbor_count, SimpleGraph.neighborSet_bot]
  simp [sample]

def family : Registration arena.{u} (type_of% (@neighbor_count.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@neighbor_count.{u}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@neighbor_count.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `FourPhaseGraph.neighbor_count.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.FourPhaseGraph.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => Nat.card (G.neighborSet p.vertex))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FourPhaseGraph
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "fn", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[ "arg" ]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.FiniteGeometry.FourPhaseGraph
