/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation
   mirror-E: none(waiver:open-problem-resolution-has-no-escape-mirror)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.claim; result=D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.result; claim=D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.claim
   digest: A six-cycle with two leaves at one vertex and one at its opposite vertex refutes connected zero-forcing log-concavity. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.UnicyclicLogConcavityRefutation

open SimpleGraph
open ConnectedForcingCrossingRefutation (connectedForcing coefficient)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)

private def unicyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧
    ∀ (w : V) (q : G.Walk w w), q.IsCycle → q.edgeSet = p.edgeSet

/-- The universal affirmative answer to the log-concavity question in Problem 6.2. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), unicyclic G →
    ∀ i : ℕ, coefficient G i * coefficient G (i + 2) ≤ coefficient G (i + 1) ^ 2

private def graphEdges : Finset (Sym2 (Fin 9)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 6), s(0, 7), s(3, 8)}

private def graph : SimpleGraph (Fin 9) := SimpleGraph.fromEdgeSet (graphEdges : Set _)

private instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (s(u, v) ∈ graphEdges ∧ u ≠ v))

private def cycle : graph.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (by decide) .nil

private def edgeNeighbors (F : Finset (Sym2 (Fin 9))) (v : Fin 9) : Finset (Fin 9) :=
  Finset.univ.filter fun w => s(v, w) ∈ F

private theorem degree_certificate :
    ∀ F : ↥(graphEdges.powerset), F.val.Nonempty →
      (∀ v : Fin 9, (edgeNeighbors F.val v).Nonempty → (edgeNeighbors F.val v).card = 2) →
      F.val = cycle.edges.toFinset := by
  decide +kernel

private theorem graph_unicyclic : unicyclic graph := by
  refine ⟨by decide +kernel, 0, cycle, ?_, ?_⟩
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide +kernel, by
      intro h
      have hlen := congrArg (fun p : graph.Walk 0 0 => p.length) h
      have hcycle : cycle.length = 6 := rfl
      simp [hcycle] at hlen,
      by decide +kernel⟩
  · intro w q hq
    have hedges : q.edges.toFinset ⊆ graphEdges := by
      intro e he
      have h := q.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at h
      exact h.1
    have hnonempty : q.edges.toFinset.Nonempty := by
      cases h : q.edges with
      | nil => exact (hq.not_nil (Walk.edges_eq_nil.mp h)).elim
      | cons e es => exact ⟨e, by simp⟩
    have hdegree (v : Fin 9) (hv : (edgeNeighbors q.edges.toFinset v).Nonempty) :
        (edgeNeighbors q.edges.toFinset v).card = 2 := by
      have hn : (edgeNeighbors q.edges.toFinset v : Set (Fin 9)) = q.toSubgraph.neighborSet v := by
        ext x
        simp only [Finset.mem_coe, edgeNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, SimpleGraph.Subgraph.mem_neighborSet,
          Walk.adj_toSubgraph_iff_mem_edges]
      obtain ⟨x, hx⟩ := hv
      have hx' : x ∈ q.toSubgraph.neighborSet v := by
        rw [← hn]
        exact hx
      have hadj : q.toSubgraph.Adj v x := hx'
      have hs : v ∈ q.support :=
        q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert hadj)
      rw [← Set.ncard_coe_finset, hn]
      exact hq.ncard_neighborSet_toSubgraph_eq_two hs
    have hcert :=
      degree_certificate ⟨q.edges.toFinset, Finset.mem_powerset.mpr hedges⟩ hnonempty hdegree
    ext e
    change e ∈ q.edges ↔ e ∈ cycle.edges
    simpa only [List.mem_toFinset] using (Finset.ext_iff.mp hcert e)

private def forts : Finset (Finset (Fin 9)) :=
  {{6, 7}, {1, 2, 4, 5}, {1, 2, 6, 8}, {1, 2, 7, 8}, {1, 3, 5, 8},
   {4, 5, 6, 8}, {4, 5, 7, 8}}

private instance (F : Finset (Fin 9)) : Decidable (IsFort graph F) := by
  unfold IsFort
  infer_instance

private theorem forts_valid : ∀ F : ↥forts, IsFort graph F.val := by
  decide +kernel

private theorem forts_cover :
    ∀ F : Finset (Fin 9), IsFort graph F → ∃ H : ↥forts, H.val ⊆ F := by
  decide +kernel

private def hitsForts (S : Finset (Fin 9)) : Prop :=
  ∀ F : ↥forts, ¬ Disjoint S F.val

private instance (S : Finset (Fin 9)) : Decidable (hitsForts S) := by
  unfold hitsForts
  infer_instance

private theorem zeroForcing_iff_hitsForts (S : Finset (Fin 9)) :
    IsZeroForcing graph (S : Set (Fin 9)) ↔ hitsForts S := by
  classical
  constructor
  · intro hz F hd
    obtain ⟨v, hv⟩ := (forts_valid F).1
    exact IsFort.not_black_of_disjoint graph S F.val (forts_valid F) hd hv (hz v)
  · intro hh v
    by_contra hv
    let F := Finset.univ.filter fun x => ¬ Black graph (S : Set (Fin 9)) x
    have memF (x : Fin 9) : x ∈ F ↔ ¬ Black graph (S : Set (Fin 9)) x := by
      simp [F]
    have hF : IsFort graph F := by
      refine ⟨⟨v, (memF v).2 hv⟩, ?_⟩
      intro u hu hcard
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      have hw' : w ∈ finiteNeighbors graph u ∩ F := by rw [hw]; simp
      have huw : graph.Adj u w := by
        simpa [finiteNeighbors] using (Finset.mem_inter.mp hw').1
      apply (memF w).1 (Finset.mem_inter.mp hw').2
      refine Black.force (not_not.mp (fun h => hu ((memF u).2 h))) huw ?_
      intro x hux hxw
      by_contra hx
      have hm : x ∈ finiteNeighbors graph u ∩ F :=
        Finset.mem_inter.mpr ⟨by simp [finiteNeighbors, hux], (memF x).2 hx⟩
      rw [hw, Finset.mem_singleton] at hm
      exact hxw hm
    have hd : Disjoint S F := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hf
      exact (memF x).1 hf (Black.init hx)
    obtain ⟨H, hH⟩ := forts_cover F hF
    exact hh H (Finset.disjoint_of_subset_right hH hd)

private def certCount (i : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin 9) =>
    S.card = i ∧ hitsForts S ∧ (graph.induce (S : Set (Fin 9))).Connected).card

private theorem coefficient_eq_certCount (i : ℕ) : coefficient graph i = certCount i := by
  classical
  unfold coefficient certCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro S _
  rw [connectedForcing, zeroForcing_iff_hitsForts]
  constructor
  · exact fun h => ⟨h.1, h.2.2, h.2.1⟩
  · exact fun h => ⟨h.1, h.2.2, h.2.1⟩

set_option maxHeartbeats 1500000 in
/-- The connected zero-forcing polynomial can fail log-concavity on a unicyclic graph. -/
theorem result : ¬ claim := by
  intro h
  have h4 : coefficient graph 4 = 4 := (coefficient_eq_certCount 4).trans (by decide +kernel)
  have h5 : coefficient graph 5 = 7 := (coefficient_eq_certCount 5).trans (by decide +kernel)
  have h6 : coefficient graph 6 = 18 := (coefficient_eq_certCount 6).trans (by decide +kernel)
  have hm := h (Fin 9) graph graph_unicyclic 4
  change coefficient graph 4 * coefficient graph 6 ≤ coefficient graph 5 ^ 2 at hm
  rw [h4, h5, h6] at hm
  norm_num at hm

#print axioms result

end D5.S3.Combinatorics.Graph.ZeroForcing.UnicyclicLogConcavityRefutation
