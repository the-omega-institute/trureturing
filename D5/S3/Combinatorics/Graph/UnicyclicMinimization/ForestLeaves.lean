/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/ForestLeaves
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A vertex with no child in its rooted cycle attachment is not a cut vertex. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GraphBasics
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest

open SimpleGraph Relation
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)

open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (cycleVertex cycleVertex_injective mem_cycleSupport_iff cycleEdge_iff cycleVertex_adj_iff root root_mem_support root_eq_of_reachable root_eq_self depth Child Descendant depth_eq_zero_iff child_has_parent descendant_of_root descendant_root descendant_depth_le siblings_descendants_disjoint native_adj_iff_child_or_cycle)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a}
variable {hG : G.Connected}

private abbrev Childless (c : G.Walk a a) (hG : G.Connected) (v : V) :=
  ∀ w, ¬ Child c hG v w

theorem childless_noncut (hc : UniqueCycle c) {m : ℕ}
    [Finite V] (hlen : c.length = m + 3) (hU : IsUnicyclic G)
    {v : V} (hv : Childless c hU.1 v) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  let := Fintype.ofFinite V
  by_cases hvs : v ∈ c.support
  · obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen v).mp hvs
    have hinter : i - 1 ≠ i + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
      exact ne_of_beq_false rfl
    have hprev : (cycleGraph (m + 3)).Adj i (i - 1) := by
      change _ ∈ (cycleGraph (m + 3)).neighborSet i
      simp [cycleGraph_neighborSet]
    have hnext : (cycleGraph (m + 3)).Adj i (i + 1) := by
      change _ ∈ (cycleGraph (m + 3)).neighborSet i
      simp [cycleGraph_neighborSet]
    let e := s(cycleVertex c i, cycleVertex c (i - 1))
    let T := G.deleteEdges {e}
    have hT := cycle_deletion_tree hU hc.1
      ((cycleEdge_iff hc.1 hlen i (i - 1)).mpr hprev)
    have hdeg : T.degree (cycleVertex c i) = 1 := by
      apply degree_eq_one_iff_existsUnique_adj.mpr
      have hn := cycleVertex_injective hc.1 hlen
      have hstep := (cycleVertex_adj_iff hc hlen i (i + 1)).mpr hnext
      refine ⟨cycleVertex c (i + 1), deleteEdges_adj.mpr ⟨hstep, ?_⟩, ?_⟩
      · intro he
        change s(cycleVertex c i, cycleVertex c (i + 1)) = e at he
        rcases Sym2.eq_iff.mp he with ⟨_, hh⟩ | ⟨hh, _⟩
        · exact hinter (hn hh).symm
        · exact ((cycleGraph (m + 3)).ne_of_adj hprev) (hn hh)
      · intro w hw
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hw
        rcases (native_adj_iff_child_or_cycle (hG := hU.1) hc hlen _ _).mp hadj with
          hch | hpar | ⟨j, k, hj, rfl, h⟩
        · exact (hv w hch).elim
        · have hz := (depth_eq_zero_iff (hG := hU.1) hc _).mpr
            (c.getVert_mem_support i.val)
          have hpos := hpar.2
          change depth c hU.1 (cycleVertex c i) = 0 at hz
          rw [hz] at hpos
          omega
        · have hj' := hn hj
          subst j
          change k ∈ (cycleGraph (m + 3)).neighborSet i at h
          rw [cycleGraph_neighborSet] at h
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
          rcases h with h | h
          · have : k = i - 1 := h
            subst k
            exact (hne rfl).elim
          · have : k = i + 1 := h
            exact congrArg (cycleVertex c) this
    exact (hT.connected.induce_compl_singleton_of_degree_eq_one hdeg).mono
      (fun _ _ h => (G.deleteEdges_le {e}) (induce_adj.mp h))
  · obtain ⟨u, hu, huv⟩ := child_has_parent (hG := hU.1) hc hvs
    have hdeg : G.degree v = 1 := by
      apply degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨u, (deleteEdges_adj.mp hu.1).1.symm, ?_⟩
      intro w hw
      rcases (native_adj_iff_child_or_cycle (hG := hU.1) hc hlen _ _).mp hw with
        hch | hpar | ⟨j, _, hj, _, _⟩
      · exact (hv w hch).elim
      · exact huv w hpar
      · exact (hvs (hj ▸ c.getVert_mem_support j.val)).elim
    exact hU.1.induce_compl_singleton_of_degree_eq_one hdeg

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
