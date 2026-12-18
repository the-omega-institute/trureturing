import D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
import D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! The length operand in the chain-bypass hypotheses. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaSpearmanGraph MostafaPerfectReversal

universe u

namespace LiftedAttainment

open SimpleGraph MostafaMinimumOrder MostafaPerfectReversal MostafaBoundedGeodesics
open MostafaFiniteRank

abbrev graph : SimpleGraph (ULift.{u} (Fin 8)) :=
  attainmentGraph.comap ULift.down

instance : DecidableRel graph.{u}.Adj := fun a b =>
  inferInstanceAs (Decidable (attainmentGraph.Adj a.down b.down))

def iso : graph.{u} ≃g attainmentGraph :=
  SimpleGraph.Iso.comap Equiv.ulift attainmentGraph

theorem connected : graph.{u}.Connected :=
  iso.connected_iff.mpr attainment_graph_connected_reverses.1

private abbrev d (v : ULift.{u} (Fin 8)) := graph.degree v
private abbrev d₀ (v : Fin 8) := attainmentGraph.degree v
private abbrev b := score graph.{u}
private abbrev b₀ := score attainmentGraph

private def measures {V : Type*} [Fintype V] [LinearOrder V]
    (degrees : V → ℕ) (scores : V → ℚ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℚ × ℚ × ℚ :=
  ((Finset.image degrees Finset.univ).card, concordant degrees scores, discordant degrees scores,
    degreeTies degrees scores, scoreTies degrees scores, rankDot degrees degrees,
    rankDot scores scores, rankDot degrees scores)

set_option maxHeartbeats 2000000 in
-- Comparing the bounded geodesic readouts requires reducing finite walk counts in the kernel.
private theorem measure_transport : measures d.{u} b.{u} = measures d₀ b₀ := by
  simp only [measures, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals decide +kernel

theorem reverses : Reverses graph.{u} := by
  have h := attainment_graph_connected_reverses.2
  unfold Reverses at h ⊢
  have hfin : score attainmentGraph = MostafaSpearmanGraph.betweenness attainmentGraph :=
    funext (score_eq_betweenness attainmentGraph)
  have hlift : score graph.{u} = MostafaSpearmanGraph.betweenness graph.{u} :=
    funext (score_eq_betweenness graph.{u})
  rw [← hfin] at h
  rw [← hlift]
  change (Finset.image d Finset.univ).card = 2 ∧
    0 < concordant d b + discordant d b ∧ 0 < tauDenominator d b ∧
    0 < spearmanDenominator d b ∧ gamma d b = -1 ∧ tauB d b = -1 ∧ spearman d b = -1
  change (Finset.image d₀ Finset.univ).card = 2 ∧
    0 < concordant d₀ b₀ + discordant d₀ b₀ ∧ 0 < tauDenominator d₀ b₀ ∧
    0 < spearmanDenominator d₀ b₀ ∧ gamma d₀ b₀ = -1 ∧
    tauB d₀ b₀ = -1 ∧ spearman d₀ b₀ = -1 at h
  have heq := measure_transport.{u}
  simp only [measures, Prod.mk.injEq] at heq
  obtain ⟨hd, hc, hdc, hdt, hst, hdd, hbb, hdb⟩ := heq
  simpa only [hd, gamma, tauB, tauDenominator, spearman,
    spearmanDenominator, hc, hdc, hdt, hst, hdd, hbb, hdb] using h

theorem degree_zero : 2 < graph.{u}.degree (⟨0⟩ : ULift.{u} (Fin 8)) := by
  rw [← iso.degree_eq]
  decide +kernel

end LiftedAttainment

private abbrev Params := Σ V : Type u, Σ _ : SimpleGraph V, Σ _ : V, V

private abbrev lengthSignature : Signature where
  Params := Params.{u}
  State k := k.2.1.Walk k.2.2.1 k.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization lengthSignature.{u} :=
  realize lengthSignature (fun _ _ p => p.length) (fun e => nomatch e)

private def lengthTwo : Realization lengthSignature.{u} :=
  realize lengthSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := lengthSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [LinearOrder V], G.Connected →
    ∀ {a b : V} {p : G.Walk a b}, p.IsPath →
    2 ≤ R.readout () ⟨V, G, a, b⟩ p →
    (∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2) →
    2 < G.degree a → 2 < G.degree b → ∀ q : G.Walk a b,
    (∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support) →
    ¬ Reverses G

private theorem bridge : (type_of% @not_reverses_of_chain_bypass.{u}) ↔
    arena.{u}.Law actual.{u} :=
  Iff.rfl

private theorem dependence : ObservationalDependence lengthSignature.{u} actual.{u} := by
  intro i
  let V := ULift.{u} (Fin 2)
  let v : V := ⟨0⟩
  let w : V := ⟨1⟩
  let G : SimpleGraph V := ⊤
  have hvw : G.Adj v w := by decide
  have hwv := hvw.symm
  let p : G.Walk v v := .nil
  let q : G.Walk v v := .cons hvw (.cons hwv .nil)
  refine ⟨⟨V, G, v, v⟩, p, q, ?_⟩
  change (0 : ℕ) ≠ 2
  decide

private theorem lengthTwoFails : ¬ arena.{u}.Law lengthTwo.{u} := by
  intro h
  let a : ULift.{u} (Fin 8) := ⟨0⟩
  let p : LiftedAttainment.graph.{u}.Walk a a := .nil
  refine h LiftedAttainment.graph LiftedAttainment.connected (p := p) (by simp [p]) (by decide)
    ?_ LiftedAttainment.degree_zero LiftedAttainment.degree_zero p ?_ LiftedAttainment.reverses
  · intro j _ hj
    change j < 0 at hj
    omega
  · intro j _ hj
    change j < 0 at hj
    omega

private theorem sensitivity : Sensitivity arena.{u} actual.{u} := by
  constructor
  · intro i
    refine ⟨lengthTwo, ?_, ?_, lengthTwoFails⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% @not_reverses_of_chain_bypass.{u}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@not_reverses_of_chain_bypass.{u}), lengthTwo, lengthTwoFails⟩
  sensitivity := sensitivity
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@MostafaSpearmanGraph.not_reverses_of_chain_bypass.{u})
    (Realization lengthSignature.{u}) Unit Unit where
  unitName := `MostafaSpearmanGraph.not_reverses_of_chain_bypass.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthSignature.{u} (fun _ _ p => p.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
    definition := none
    coordinates := #[0, 2, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

namespace PathEdges

open scoped Sym2

private abbrev edgeSignature : Signature where
  Params := Params.{u}
  State k := k.2.1.Walk k.2.2.1 k.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ k := List (Sym2 k.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def edges : Realization edgeSignature.{u} :=
  realize edgeSignature (fun _ _ p => p.edges) (fun e => nomatch e)

private def empty : Realization edgeSignature.{u} :=
  realize edgeSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev edgeArena : Arena where
  signature := edgeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y a b : V}, G.Adj x y → G.degree x = 2 →
    a ≠ x → b ≠ x → ∀ {p : G.Walk a b}, p.IsPath → x ∈ p.support →
    s(x, y) ∈ R.readout () ⟨V, G, a, b⟩ p

private theorem emptyFails : ¬ edgeArena.{u}.Law empty.{u} := by
  intro h
  let V := ULift.{u} (Fin 3)
  let a : V := ⟨0⟩
  let x : V := ⟨1⟩
  let b : V := ⟨2⟩
  let G : SimpleGraph V := ⊤
  letI : DecidableRel G.Adj := fun v w => inferInstanceAs (Decidable (v ≠ w))
  have hax : G.Adj a x := by decide
  have hxb : G.Adj x b := by decide
  let p : G.Walk a b := .cons hax (.cons hxb .nil)
  have hp : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, a, x, b] <;> decide
  have hx : x ∈ p.support := by simp [p]
  exact List.not_mem_nil (h G (p := p) hxb (by decide) (by decide) (by decide) hp hx)

private theorem edgesDepend : ObservationalDependence edgeSignature.{u} edges.{u} := by
  intro role
  let V := ULift.{u} (Fin 2)
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  let G : SimpleGraph V := ⊤
  have hab : G.Adj a b := by decide
  let p : G.Walk a a := .cons hab (.cons hab.symm .nil)
  refine ⟨⟨V, G, a, a⟩, .nil, p, ?_⟩
  simp [edges, realize, p]

def edgesFamily : Registration edgeArena.{u}
    (type_of% @mem_edges_of_degree_two.{u}) where
  actual := edges
  bridge := Iff.rfl
  variation := ⟨@mem_edges_of_degree_two.{u}, empty, emptyFails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨empty, ?_, ?_, emptyFails⟩
      · intro other h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := edgesDepend

def edgesAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mem_edges_of_degree_two.{u}) (Realization edgeSignature.{u}) Unit Unit where
  unitName := `MostafaSpearmanGraph.mem_edges_of_degree_two.__information_unit
  realizationName := ``edgesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨edgeArena.{u}⟩
  objectArena := .source ⟨edgeArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source edgeArena.{u} ⟨edgesFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature.{u} (fun _ _ p => p.edges) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
    definition := none
    coordinates := #[0, 2, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PathEdges

end Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
