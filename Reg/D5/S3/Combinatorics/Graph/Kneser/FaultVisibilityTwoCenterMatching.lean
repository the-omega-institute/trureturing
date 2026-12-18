import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Source-bound observations of selected-pair cardinality, triple edges, and vertex degrees. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => Finset (Edge p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev matchingArena : Arena where
  signature := signature
  Law R := ∀ (n k : ℕ), 100 ≤ n → 2 * n - 9 ≤ k → k ≤ 2 * n - 13 + (n - 2) / 2 →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge n), R.readout () ⟨n, k⟩ X = q ∧ MutualShortest X k}
      (n.choose 2 - (k + 10))

private theorem rejected_law : ¬ matchingArena.Law rejected := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 100 191 (by decide) (by decide) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ 4749) hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge 100 := ⟨{0, 1}, by decide⟩
  refine ⟨⟨100, 191⟩, ∅, {e}, ?_⟩
  simp [actual, realize]

def matchingSource : Registration matchingArena (type_of% (@mutual_two_center_matching_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_two_center_matching_exact, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity matchingArena.Law actual rejected
    rejected_law
  dependence := actual_depends

def matchingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_two_center_matching_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_two_center_matching_exact "__information_unit"
  realizationName := ``matchingSource
  realizationSource := none
  generated := false
  arena := .source ⟨matchingArena⟩
  objectArena := .source ⟨matchingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source matchingArena ⟨matchingSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the five theorem binders and select X.card in the attainment predicate.
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

section ActiveTripleReadouts

open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.ActiveTriples

universe u

private abbrev GraphParams :=
  Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
    Σ G : SimpleGraph V, DecidableRel G.Adj

abbrev tripleSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature GraphParams.{u}
    (fun p => Finset p.1) (fun _ => ℕ)

def tripleActual : Realization tripleSignature.{u} :=
  realize tripleSignature
    (fun _ p T => (@DegreeTriple.internal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 T).card)
    (fun a => nomatch a)

private def tripleRejected : Realization tripleSignature.{u} :=
  realize tripleSignature (fun _ _ _ => 2) (fun a => nomatch a)

private def auditCycle : SimpleGraph (ULift.{u} (Fin 7)) :=
  (SimpleGraph.cycleGraph 7).comap Equiv.ulift

private instance auditCycleDecidable : DecidableRel (auditCycle.{u}).Adj :=
  fun a b => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 7).Adj a.down b.down))

private theorem cycle_not_universal (a : ULift.{u} (Fin 7)) : ¬ auditCycle.IsUniversal a := by
  have hcycle : ∀ i : Fin 7, ¬ ∀ j : Fin 7, i ≠ j → (SimpleGraph.cycleGraph 7).Adj i j :=
    by decide
  intro ha
  exact hcycle a.down (fun b hb =>
    ha (show a ≠ ULift.up b from fun h => hb (congrArg ULift.down h)))

abbrev activeArena : Arena where
  signature := tripleSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, ¬G.IsUniversal a) → G.edgeFinset.card < 2 * Fintype.card V - 4 → ∀ a : V,
      ∃ T : Finset V, T.card = 3 ∧ a ∈ T ∧
        R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ T ≤ 1

private theorem active_rejected : ¬ activeArena.{u}.Law tripleRejected := by
  intro h
  obtain ⟨_, _, _, hcount⟩ := h auditCycle.{u} cycle_not_universal (by decide) (ULift.up 0)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hcount

private theorem triple_depends : ObservationalDependence tripleSignature.{u} tripleActual := by
  intro role
  cases role
  exact ⟨⟨ULift.{u} (Fin 7), inferInstance, inferInstance, auditCycle, inferInstance⟩,
    {ULift.up 0, ULift.up 1}, ∅, by decide⟩

def activeSource :
    Registration activeArena.{u} (type_of% (@active_triple_of_no_universal.{u})) where
  actual := tripleActual
  bridge := Iff.rfl
  variation := ⟨@active_triple_of_no_universal, tripleRejected, active_rejected⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity activeArena.Law
      tripleActual tripleRejected active_rejected
  dependence := triple_depends

def activeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@active_triple_of_no_universal.{u}) (Realization tripleSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``active_triple_of_no_universal "__information_unit"
  realizationName := ``activeSource
  realizationSource := none
  generated := false
  arena := .source ⟨activeArena⟩
  objectArena := .source ⟨activeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source activeArena ⟨activeSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize tripleSignature tripleActual.readout tripleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev DegreeParams :=
  Σ V : Type u, Σ _ : Fintype V, Σ G : SimpleGraph V, DecidableRel G.Adj

abbrev degreeSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeParams.{u}
    (fun p => p.1) (fun _ => ℕ)

def degreeActual : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ p a =>
    letI := p.2.1
    letI := p.2.2.2
    p.2.2.1.degree a) (fun a => nomatch a)

private def degreeRejected : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ _ _ => 22) (fun a => nomatch a)

abbrev degreeArena : Arena where
  signature := degreeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ}, ActiveTouchCap G c → G.edgeFinset.card < 2 * Fintype.card V - 4 →
      (∀ a, ¬G.IsUniversal a) → ∀ a,
        R.readout () ⟨V, inferInstance, G, inferInstance⟩ a ≤ c

private theorem degree_rejected : ¬ degreeArena.{u}.Law degreeRejected := by
  intro h
  have hcap : ActiveTouchCap auditCycle.{u} 21 := by
    intro T _ _
    apply (Finset.card_le_card ?_).trans (show auditCycle.{u}.edgeFinset.card ≤ 21 by decide)
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    rw [SimpleGraph.incidenceFinset_eq_filter] at hv
    exact (Finset.mem_filter.mp hv).1
  have hbound := h auditCycle.{u} hcap (by decide) cycle_not_universal (ULift.up 0)
  exact (by decide : ¬ (22 : ℕ) ≤ 21) hbound

private def auditPath : SimpleGraph (ULift.{u} (Fin 3)) :=
  (SimpleGraph.pathGraph 3).comap Equiv.ulift

private instance auditPathDecidable : DecidableRel (auditPath.{u}).Adj :=
  fun a b => inferInstanceAs (Decidable ((SimpleGraph.pathGraph 3).Adj a.down b.down))

private theorem degree_depends : ObservationalDependence degreeSignature.{u} degreeActual := by
  intro role
  cases role
  exact ⟨⟨ULift.{u} (Fin 3), inferInstance, auditPath, inferInstance⟩,
    ULift.up 0, ULift.up 1, by decide⟩

def degreeSource : Registration degreeArena.{u} (type_of% (@degree_le_of_activeTouchCap.{u})) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degree_le_of_activeTouchCap, degreeRejected, degree_rejected⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity degreeArena.Law
      degreeActual degreeRejected degree_rejected
  dependence := degree_depends

def degreeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_le_of_activeTouchCap.{u}) (Realization degreeSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``degree_le_of_activeTouchCap "__information_unit"
  realizationName := ``degreeSource
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize degreeSignature degreeActual.readout degreeActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActiveTripleReadouts

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityTwoCenterMatching
