import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness

/-! Source-bound audits for the degree-thirteen graph witness. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility
  (minDegree_le_connectivity vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

private theorem singleRoleSensitivity (A : Arena.{0, 0, 0, 0, 0})
    (role : A.signature.Role = Unit) (anchor : A.signature.Anchor = Empty)
    (actual rejected : Realization A.signature) (h : ¬ A.Law rejected) :
    Sensitivity A actual := by
  constructor
  · intro i
    have hRole : Subsingleton A.signature.Role := role ▸ inferInstanceAs (Subsingleton Unit)
    have hAnchor : IsEmpty A.signature.Anchor := anchor ▸ inferInstanceAs (IsEmpty Empty)
    exact ⟨rejected, fun j hji => (hji (@Subsingleton.elim _ hRole j i)).elim,
      funext (fun e => (hAnchor.false e).elim), h⟩
  · intro e
    have hAnchor : IsEmpty A.signature.Anchor := anchor ▸ inferInstanceAs (IsEmpty Empty)
    exact (hAnchor.false e).elim

namespace Connected

private abbrev signature : Signature where
  Params := Unit
  State _ := SimpleGraph (Fin 16)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ G => @decide G.Connected (Classical.propDecidable _))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () graph = true

private theorem rejectsFalse : ¬ arena.Law rejected := by
  change ¬ (false = true)
  decide

private theorem bridge : (type_of% connected) ↔ arena.Law actual := by
  change graph.Connected ↔ @decide graph.Connected (Classical.propDecidable _) = true
  exact ⟨@decide_eq_true graph.Connected (Classical.propDecidable _),
    @of_decide_eq_true graph.Connected (Classical.propDecidable _)⟩

noncomputable def evidence : Registration arena (type_of% connected) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp connected, rejected, rejectsFalse⟩
  sensitivity := singleRoleSensitivity arena rfl rfl actual rejected rejectsFalse
  dependence := by
    intro _
    refine ⟨(), graph, ⊥, ?_⟩
    change @decide graph.Connected (Classical.propDecidable _) ≠
      @decide (⊥ : SimpleGraph (Fin 16)).Connected (Classical.propDecidable _)
    have hYes : @decide graph.Connected (Classical.propDecidable _) = true :=
      @decide_eq_true graph.Connected (Classical.propDecidable _) connected
    have hNo : @decide (⊥ : SimpleGraph (Fin 16)).Connected (Classical.propDecidable _) = false :=
      @decide_eq_false (⊥ : SimpleGraph (Fin 16)).Connected (Classical.propDecidable _)
        SimpleGraph.not_connected_bot
    simp [hYes, hNo]

noncomputable def binding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      connected (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness.connected.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ G => @decide G.Connected (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Connected

namespace EdgeOrbits

private abbrev signature : Signature where
  Params := Unit
  State _ := graph ≃g graph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := graph.edgeSet
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ f => f.mapEdgeSet crossEdge) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => matchingEdge) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ e : graph.edgeSet,
    (∃ f : graph ≃g graph, f.mapEdgeSet matchingEdge = e) ∨
      (∃ f : graph ≃g graph, R.readout () () f = e)

private def Twins (u v : Fin 16) : Prop :=
  ∀ w : Fin 16, w ≠ u → w ≠ v → (graph.Adj u w ↔ graph.Adj v w)

private theorem twinsMap (f : graph ≃g graph) {u v : Fin 16} (h : Twins u v) :
    Twins (f u) (f v) := by
  intro w hwu hwv
  obtain ⟨x, rfl⟩ := f.surjective w
  have hx := h x (fun e => hwu (congrArg f e)) (fun e => hwv (congrArg f e))
  exact f.map_adj_iff.trans (hx.trans f.map_adj_iff.symm)

private theorem matchingCannotReach {v : Fin 16} {e : graph.edgeSet}
    (he : e.val = s(0, v)) (hn : ¬ Twins 0 v) (f : graph ≃g graph) :
    f.mapEdgeSet matchingEdge ≠ e := by
  intro h
  have hm : Twins (0 : Fin 16) 1 := by
    unfold Twins
    decide +kernel
  have ht := twinsMap f hm
  have hEnds : s(f (0 : Fin 16), f (1 : Fin 16)) = s(0, v) :=
    (congrArg Subtype.val h).trans he
  rcases Sym2.eq_iff.mp hEnds with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁] at ht
    exact hn ht
  · rw [h₀, h₁] at ht
    exact hn (fun x hx hy => (ht x hy hx).symm)

private def otherCrossEdge : graph.edgeSet := ⟨s(0, 8), by decide +kernel⟩

private theorem crossEdgeNotTwins : ¬ Twins (0 : Fin 16) 4 := by
  unfold Twins
  decide +kernel

private theorem otherCrossEdgeNotTwins : ¬ Twins (0 : Fin 16) 8 := by
  unfold Twins
  decide +kernel

private theorem rejectsMatching : ¬ arena.Law rejected := by
  intro h
  rcases h crossEdge with ⟨f, hf⟩ | ⟨_, hf⟩
  · exact matchingCannotReach rfl crossEdgeNotTwins f hf
  · have hne : s((0 : Fin 16), (1 : Fin 16)) ≠ s(0, 4) := by decide +kernel
    exact hne (congrArg Subtype.val hf)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  have reachesCross (e : graph.edgeSet) (hn : ∀ f : graph ≃g graph, f.mapEdgeSet matchingEdge ≠ e) :
      ∃ f : graph ≃g graph, f.mapEdgeSet crossEdge = e := by
    exact (atMostTwoEdgeOrbits e).resolve_left (fun ⟨f, hf⟩ => hn f hf)
  obtain ⟨f, hf⟩ := reachesCross crossEdge (matchingCannotReach rfl crossEdgeNotTwins)
  obtain ⟨g, hg⟩ := reachesCross otherCrossEdge (matchingCannotReach rfl otherCrossEdgeNotTwins)
  refine ⟨(), f, g, ?_⟩
  change f.mapEdgeSet crossEdge ≠ g.mapEdgeSet crossEdge
  rw [hf, hg]
  intro h
  have hne : s((0 : Fin 16), (4 : Fin 16)) ≠ s(0, 8) := by decide +kernel
  exact hne (congrArg Subtype.val h)

def evidence : Registration arena (type_of% @atMostTwoEdgeOrbits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨atMostTwoEdgeOrbits, rejected, rejectsMatching⟩
  sensitivity := singleRoleSensitivity arena rfl rfl actual rejected rejectsMatching
  dependence := depends

def binding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@atMostTwoEdgeOrbits) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness.atMostTwoEdgeOrbits.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => f.mapEdgeSet crossEdge) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EdgeOrbits

namespace ConnectivityBound

private abbrev signature : Signature where
  Params := Unit
  State _ := SimpleGraph (Fin 16)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 13) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () graph ≤ 12

private theorem rejectsThirteen : ¬ arena.Law rejected := by
  change ¬ (13 : ℕ) ≤ 12
  decide

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), graph, ⊤, ?_⟩
  change vertexConnectivity graph ≠ vertexConnectivity (⊤ : SimpleGraph (Fin 16))
  have hlower : (⊤ : SimpleGraph (Fin 16)).minDegree ≤
      vertexConnectivity (⊤ : SimpleGraph (Fin 16)) := by
    apply minDegree_le_connectivity
    intro C _ x y
    by_cases hxy : x = y
    · exact hxy ▸ Reachable.refl x
    · exact (show ((⊤ : SimpleGraph (Fin 16)).induce {v | v ∉ C}).Adj x y from
        fun he => hxy (Subtype.ext he)).reachable
  have hd : (⊤ : SimpleGraph (Fin 16)).minDegree = 15 := by decide +kernel
  have hu := connectivity_le_twelve
  omega

noncomputable def evidence : Registration arena (type_of% connectivity_le_twelve) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨connectivity_le_twelve, rejected, rejectsThirteen⟩
  sensitivity := singleRoleSensitivity arena rfl rfl actual rejected rejectsThirteen
  dependence := depends

noncomputable def binding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      connectivity_le_twelve (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness.connectivity_le_twelve.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConnectivityBound

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
