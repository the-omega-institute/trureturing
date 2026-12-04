/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/GraphBasics
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Connects edge count and the unique cycle and transports counts across graph isomorphism. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

/-- This counts vertex subsets inducing connected graphs. Mathlib's `Connected`
includes nonemptiness of the induced vertex type. -/
noncomputable def connectedSetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {S : Set V // (G.induce S).Connected}

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The source defines unicyclicity by connectedness and equality of edge and vertex counts. -/
def IsUnicyclic [Finite V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Nat.card G.edgeSet = Nat.card V

/-- The paper counts vertices whose induced vertex-deletion graph is disconnected. -/
noncomputable def cutCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ¬ (G.induce ({v}ᶜ : Set V)).Connected}

theorem connectedSetCount_iso (e : G ≃g H) : connectedSetCount G = connectedSetCount H := by
  unfold connectedSetCount
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv.setCongr ?_
  intro S
  have h : Set.BijOn e S (e.toEquiv.setCongr S) := e.toEquiv.bijOn_image
  exact (e.induce h).connected_iff

private theorem delete_edge_card [Finite V] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  change (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one he

theorem cycle_deletion_tree [Finite V] (hG : IsUnicyclic G)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    (G.deleteEdges {e}).IsTree := by
  have heg := p.edges_subset_edgeSet he
  refine isTree_iff_connected_and_card.mpr ⟨?_, (delete_edge_card heg).trans hG.2⟩
  apply hG.1.preconnected.connected_deleteEdges_of_not_isBridge
  exact fun h => h.notMem_edges_of_isCycle hp he

/-- A connected finite graph with one edge per vertex has a unique simple cycle
as an undirected edge set. This is the cycle convention of the native forest. -/
theorem exists_uniqueCycle_of_isUnicyclic [Finite V] (hG : IsUnicyclic G) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      ∀ (w : V) (q : G.Walk w w), q.IsCycle → q.edgeSet = p.edgeSet := by
  have hn : ¬ G.IsAcyclic := by
    intro ha
    have ht := (isTree_iff_connected_and_card.mp (show G.IsTree from ⟨hG.1, ha⟩)).2
    have hcard := hG.2
    omega
  unfold IsAcyclic at hn
  push Not at hn
  obtain ⟨v, p, hp⟩ := hn
  refine ⟨v, p, hp, ?_⟩
  have unavoidable {v w : V} {p : G.Walk v v} {q : G.Walk w w}
      (hp : p.IsCycle) (hq : q.IsCycle) : p.edgeSet ⊆ q.edgeSet := by
    intro e he
    by_contra hne
    let T := G.deleteEdges {e}
    have hT := cycle_deletion_tree hG hp he
    have hqT : ∀ f ∈ q.edges, f ∈ T.edgeSet := by
      intro f hf
      change f ∈ (G.deleteEdges {e}).edgeSet
      rw [edgeSet_deleteEdges]
      exact ⟨q.edges_subset_edgeSet hf, fun heq => hne ((Set.mem_singleton_iff.mp heq) ▸ hf)⟩
    exact hT.isAcyclic (q.transfer T hqT) ((q.isCycle_transfer hqT).mpr hq)
  intro w q hq
  exact Set.Subset.antisymm (unavoidable hq hp) (unavoidable hp hq)

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
