import D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Star

/-! The bypass support and the edges of a path through a degree-two vertex. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaSpearmanGraph

universe u

private abbrev Params := Σ V : Type u, Σ _ : SimpleGraph V, Σ _ : V, V

private abbrev supportSignature : Signature where
  Params := Params.{u}
  State k := k.2.1.Walk k.2.2.1 k.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ k := List k.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization supportSignature.{u} :=
  realize supportSignature (fun _ _ q => q.support) (fun e => nomatch e)

private def emptySupport : Realization supportSignature.{u} :=
  realize supportSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := supportSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Connected →
    ∀ {a b : V} {p : G.Walk a b}, p.IsPath →
    (∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2) →
    ∀ q : G.Walk a b,
    (∀ j, 0 < j → j < p.length → p.getVert j ∉ R.readout () ⟨V, G, a, b⟩ q) →
    ¬ (betweenness G a < betweenness G p.snd ∧
      betweenness G b < betweenness G p.penultimate)

private theorem bridge : (type_of% @not_reverses_of_chain_bypass.{u}) ↔
    arena.{u}.Law actual.{u} :=
  Iff.rfl

private theorem dependence : ObservationalDependence supportSignature.{u} actual.{u} := by
  intro i
  let V := ULift.{u} (Fin 2)
  let v : V := ⟨0⟩
  let w : V := ⟨1⟩
  let G : SimpleGraph V := ⊤
  have hvw : G.Adj v w := by decide
  let q : G.Walk v v := .cons hvw (.cons hvw.symm .nil)
  refine ⟨⟨V, G, v, v⟩, .nil, q, ?_⟩
  simp [actual, realize, q]

private theorem emptySupportFails : ¬ arena.{u}.Law emptySupport.{u} := by
  intro h
  let V := ULift.{u} (Fin 3)
  let a : V := ⟨0⟩
  let x : V := ⟨1⟩
  let b : V := ⟨2⟩
  let G := starGraph x
  have hax : G.Adj a x := starGraph_center_adj' (by decide)
  have hxb : G.Adj x b := starGraph_center_adj (by decide)
  let p : G.Walk a b := .cons hax (.cons hxb .nil)
  have hp : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, a, x, b] <;> decide
  have hcard : 3 ≤ Fintype.card V := by simp [V]
  have htree := isTree_starGraph x
  have hd : G.degree x = 2 := by
    change (starGraph x).degree x = 2
    rw [degree_starGraph_center]
    simp [V]
  have ha : betweenness G a = 0 :=
    (tree_zero_iff_leaf G htree hcard a).mpr (degree_starGraph_of_ne_center (by decide))
  have hb : betweenness G b = 0 :=
    (tree_zero_iff_leaf G htree hcard b).mpr (degree_starGraph_of_ne_center (by decide))
  have hx : 0 < betweenness G x := by
    have hne : betweenness G x ≠ 0 := by
      intro hz
      have hleaf := (tree_zero_iff_leaf G htree hcard x).mp hz
      omega
    apply lt_of_le_of_ne _ hne.symm
    rw [betweenness_eq_ordered]
    exact MostafaGeometry.betweenness_nonneg x
  refine h G (connected_starGraph x) (p := p) hp ?_ p ?_ ?_
  · intro j hj hj'
    change j < 2 at hj'
    have : j = 1 := by omega
    subst j
    exact hd
  · intro j _ _
    simp [emptySupport, realize]
  · change betweenness G a < betweenness G x ∧ betweenness G b < betweenness G x
    simpa only [ha, hb] using And.intro hx hx

private theorem sensitivity : Sensitivity arena.{u} actual.{u} := by
  constructor
  · intro i
    refine ⟨emptySupport, ?_, ?_, emptySupportFails⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% @not_reverses_of_chain_bypass.{u}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@not_reverses_of_chain_bypass.{u}), emptySupport, emptySupportFails⟩
  sensitivity := sensitivity
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@MostafaSpearmanGraph.not_reverses_of_chain_bypass.{u})
    (Realization supportSignature.{u}) Unit Unit where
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
  readout := some (realize supportSignature.{u} (fun _ _ q => q.support) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
    definition := none
    coordinates := #[0, 2, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "body", "body", "body", "arg", "fn", "arg", "fn"]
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
