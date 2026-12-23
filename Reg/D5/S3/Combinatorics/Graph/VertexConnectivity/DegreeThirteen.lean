import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

/-!
# Source-bound registrations for degree-13 vertex connectivity

The exact-minimum arena varies the connectivity of the graph in the attainment
conjunct. Its universal lower bound and all witness hypotheses are part of the
law. The separate lower-bound arena varies connectivity over the original vertex
universe and its finite and decidable-equality dictionaries.
-/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility
  (vertexConnectivity connectivity_le_minDegree)
open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms (EdgeOrbitCover)
open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen
  (minimum_vertexConnectivity_degree_thirteen twelve_le_vertexConnectivity)
open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity

universe u v w x

noncomputable section

private theorem edgelessConnectivity {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] :
    vertexConnectivity (⊥ : SimpleGraph V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [SimpleGraph.minDegree_bot_eq_zero] using
    connectivity_le_minDegree (⊥ : SimpleGraph V)

private abbrev minimumSignature : Signature where
  Params := Unit
  State _ := SimpleGraph (Fin 16)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def minimumActual : Realization minimumSignature :=
  realize minimumSignature (fun _ _ G => vertexConnectivity G) (fun a => nomatch a)

private def minimumRejected : Realization minimumSignature :=
  realize minimumSignature (fun _ _ _ => 0) (fun a => nomatch a)

def minimumArena : Arena where
  signature := minimumSignature
  Law R :=
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v = 13) →
        (∃ r₁ r₂ : G.edgeSet, EdgeOrbitCover r₁ r₂) → 12 ≤ vertexConnectivity G) ∧
    (∃ (G : SimpleGraph (Fin 16)) (adjDecidable : DecidableRel G.Adj),
      letI := adjDecidable
      G.Connected ∧ (∀ v, G.degree v = 13) ∧
        (∃ r₁ r₂ : G.edgeSet, EdgeOrbitCover r₁ r₂) ∧ R.readout () () G = 12)

private theorem minimumRejects : ¬ minimumArena.{u}.Law minimumRejected := by
  intro h
  obtain ⟨_, _, _, _, _, heq⟩ := h.2
  exact (by decide : (0 : ℕ) ≠ 12) heq

def minimumFamily : Registration minimumArena.{u}
    (type_of% (@minimum_vertexConnectivity_degree_thirteen.{u})) where
  actual := minimumActual
  bridge := Iff.rfl
  variation := ⟨minimum_vertexConnectivity_degree_thirteen.{u}, minimumRejected, minimumRejects⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨minimumRejected, fun other h => (h (@Subsingleton.elim Unit _ other role)).elim,
        rfl, minimumRejects⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, heq⟩ := (minimum_vertexConnectivity_degree_thirteen.{u}).2
    refine ⟨(), G, (⊥ : SimpleGraph (Fin 16)), ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (Fin 16))
    rw [heq, edgelessConnectivity]
    decide

def minimumBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@minimum_vertexConnectivity_degree_thirteen.{u}) (Realization minimumSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen.minimum_vertexConnectivity_degree_thirteen.__information_unit
  realizationName := ``minimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena.{u}⟩
  objectArena := .source ⟨minimumArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena.{u} ⟨minimumFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize minimumSignature (fun _ _ G => vertexConnectivity G) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev LowerParams := Σ V : Type u, Σ _ : Fintype V, DecidableEq V

private abbrev lowerSignature : Signature where
  Params := LowerParams.{u}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def lowerActual : Realization lowerSignature.{u} :=
  realize lowerSignature (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G)
    (fun a => nomatch a)

private def lowerRejected : Realization lowerSignature.{u} :=
  realize lowerSignature (fun _ _ _ => 0) (fun a => nomatch a)

def lowerArena : Arena where
  signature := lowerSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 13) →
      ∀ {r₁ r₂ : G.edgeSet}, EdgeOrbitCover r₁ r₂ →
        12 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private def liftedGraph : SimpleGraph (ULift.{u} (Fin 16)) :=
  DegreeThirteenWitness.graph.comap Equiv.ulift

private instance : DecidableRel (liftedGraph.{u}).Adj := fun x y =>
  inferInstanceAs (Decidable (DegreeThirteenWitness.graph.Adj x.down y.down))

private def witnessIso : DegreeThirteenWitness.graph ≃g liftedGraph.{u} :=
  (SimpleGraph.Iso.comap Equiv.ulift DegreeThirteenWitness.graph).symm

private theorem mapEdgeSet_trans {V : Type v} {W : Type w} {X : Type x}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (f : G ≃g H) (g : H ≃g K) (e : G.edgeSet) :
    SimpleGraph.Iso.mapEdgeSet (RelIso.trans f g) e = g.mapEdgeSet (f.mapEdgeSet e) := by
  apply Subtype.ext
  change Sym2.map (g ∘ f) e.val = Sym2.map g (Sym2.map f e.val)
  exact (Sym2.map_map e.val).symm

private theorem liftedCover :
    EdgeOrbitCover (witnessIso.{u}.mapEdgeSet DegreeThirteenWitness.matchingEdge)
      (witnessIso.{u}.mapEdgeSet DegreeThirteenWitness.crossEdge) := by
  intro e
  have transport {r : DegreeThirteenWitness.graph.edgeSet}
      (h : ∃ f : DegreeThirteenWitness.graph ≃g DegreeThirteenWitness.graph,
        f.mapEdgeSet r = witnessIso.{u}.symm.mapEdgeSet e) :
      ∃ f : liftedGraph.{u} ≃g liftedGraph.{u},
        f.mapEdgeSet (witnessIso.{u}.mapEdgeSet r) = e := by
    obtain ⟨f, hf⟩ := h
    let q := witnessIso.{u}
    refine ⟨RelIso.trans q.symm (RelIso.trans f q), ?_⟩
    have hback : q.symm.mapEdgeSet (q.mapEdgeSet r) = r := q.mapEdgeSet.symm_apply_apply r
    rw [mapEdgeSet_trans, hback, mapEdgeSet_trans, hf]
    exact q.mapEdgeSet.apply_symm_apply e
  exact (DegreeThirteenWitness.atMostTwoEdgeOrbits (witnessIso.{u}.symm.mapEdgeSet e)).imp
    transport transport

private theorem liftedConnected : liftedGraph.{u}.Connected :=
  witnessIso.{u}.connected_iff.mp DegreeThirteenWitness.connected

private theorem liftedDegree (z : ULift.{u} (Fin 16)) : liftedGraph.{u}.degree z = 13 := by
  obtain ⟨a, rfl⟩ := witnessIso.{u}.surjective z
  exact (witnessIso.{u}.degree_eq a).trans (DegreeThirteenWitness.degree a)

private theorem lowerRejects : ¬ lowerArena.{u}.Law lowerRejected.{u} := by
  intro h
  have hbad : 12 ≤ 0 := h (G := liftedGraph.{u}) liftedConnected liftedDegree liftedCover
  exact (by decide : ¬ (12 : ℕ) ≤ 0) hbad

def lowerFamily : Registration lowerArena.{u} (type_of% (@twelve_le_vertexConnectivity.{u})) where
  actual := lowerActual
  bridge := Iff.rfl
  variation := ⟨@twelve_le_vertexConnectivity.{u}, lowerRejected, lowerRejects⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨lowerRejected, fun other h => (h (@Subsingleton.elim Unit _ other role)).elim,
        rfl, lowerRejects⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} (Fin 16), inferInstance, inferInstance⟩, liftedGraph.{u},
      (⊥ : SimpleGraph (ULift.{u} (Fin 16))), ?_⟩
    change vertexConnectivity liftedGraph.{u} ≠
      vertexConnectivity (⊥ : SimpleGraph (ULift.{u} (Fin 16)))
    rw [edgelessConnectivity]
    exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 12)
      (twelve_le_vertexConnectivity liftedConnected liftedDegree liftedCover))

def lowerBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@twelve_le_vertexConnectivity.{u}) (Realization lowerSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen.twelve_le_vertexConnectivity.__information_unit
  realizationName := ``lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena.{u}⟩
  objectArena := .source ⟨lowerArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerArena.{u} ⟨lowerFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize lowerSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen
