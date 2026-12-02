/- GID: D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/HaslegraveGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every gap occurs on infinitely many bipartite trees and the attainable index pairs are classified. -/

/-
admission_basis: escape-witness (exact_indices)
escape_witness: exact_indices
proof_shape: content. Exact indices combine signed walk counts with explicit positional labels and root degrees.
Direct frozen dependencies: none.
-/

import D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
import D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities

/-!
# Haslegrave's sum and difference index gap

Question 5.1 of arXiv:2104.06959v3 asks whether the difference index minus
the ceiling of half the sum index can be arbitrarily large on bipartite graphs.
Paired-grid trees realize every natural gap. The bipartite index inequalities
and leaf extensions give the exact set of attainable pairs.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap

open Finset HaslegraveIndexCore HaslegraveTree

private theorem paired_grid_sumIndex {k r ell : ℕ} (hr : 0 < r) :
    sumIndex (graph k r ell) = k + 1 + ell := by
  apply le_antisymm _ ((root_degree_ge hr).trans (degree_le_sumIndex _ root))
  calc
    sumIndex (graph k r ell) ≤ (edgeSums (graph k r ell) sumLabel).card :=
      sumIndex_le_card _ (sumLabel_injective k r ell)
    _ ≤ (sumSet k r ell).card := card_le_card fun t ht => by
      obtain ⟨u, v, hadj, rfl⟩ := (mem_edgeSums _ _ _).mp ht
      exact edge_sum_mem hadj
    _ = k + 1 + ell := sumSet_card hr

/-- Exact indices of the paired-grid tree with `ell` additional root leaves. -/
theorem exact_indices {k r ell : ℕ} (hk : 0 < k)
    (hr : (4 * k + 1) ^ (k - 1) ≤ r) (hell : ell < k) :
    sumIndex (graph k r ell) = k + 1 + ell ∧ diffIndex (graph k r ell) = k := by
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by omega)) hr
  refine ⟨paired_grid_sumIndex hrpos, le_antisymm ?_ ?_⟩
  · calc
      diffIndex (graph k r ell) ≤ (edgeDiffs (graph k r ell) diffLabel).card :=
        diffIndex_le_card _ (diffLabel_injective hrpos)
      _ ≤ (diffSet k r).card := card_le_card fun t ht => by
        obtain ⟨u, v, hadj, rfl⟩ := (mem_edgeDiffs _ _ _).mp ht
        exact edge_diff_mem hk hell hadj.symm
      _ = k := diffSet_card hrpos
  · by_contra! h
    have hc := card_le_pow_diffIndex_of_root_walks (graph k r ell) root (2 * k * r)
      (root_walks hk hrpos)
    have hp : (2 * (2 * k * r) + 1) ^ diffIndex (graph k r ell) ≤
        (2 * (2 * k * r) + 1) ^ (k - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact (walk_count_lt_vertex_card (ell := ell) hk hr).not_ge (hc.trans hp)

/-- Every sufficiently large side length realizes the prescribed gap. -/
theorem gap_of_paired_grid (gap r : ℕ)
    (hr : (4 * (2 * gap + 1) + 1) ^ (2 * gap) ≤ r) :
    diffIndex (graph (2 * gap + 1) r 0) -
      (sumIndex (graph (2 * gap + 1) r 0) + 1) / 2 = gap := by
  have hr' : (4 * (2 * gap + 1) + 1) ^ (2 * gap + 1 - 1) ≤ r := by
    simpa only [Nat.add_sub_cancel] using hr
  obtain ⟨hs, hd⟩ := exact_indices (ell := 0) (by omega) hr' (by omega)
  rw [hs, hd]
  omega

/-- Every natural gap occurs exactly on a finite bipartite tree. -/
theorem exists_bipartite_tree_exact_gap (gap : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ diffIndex G - (sumIndex G + 1) / 2 = gap := by
  let k := 2 * gap + 1
  let r := (4 * k + 1) ^ (2 * gap)
  exact ⟨Vertex k r 0, inferInstance, graph k r 0, isTree k r 0, bipartite k r 0,
    gap_of_paired_grid gap r le_rfl⟩

/-- The strict arbitrary-gap assertion in Question 5.1, with tree witnesses. -/
theorem exists_bipartite_tree_gap_gt (bound : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ bound < diffIndex G - (sumIndex G + 1) / 2 := by
  obtain ⟨V, inst, G, htree, hbip, hgap⟩ := exists_bipartite_tree_exact_gap (bound + 1)
  exact ⟨V, inst, G, htree, hbip, hgap ▸ Nat.lt_succ_self bound⟩

/-- Increasing the side parameter gives an infinite family of distinct orders
at each fixed gap. -/
theorem pairwise_nonisomorphic_gap_trees (gap : ℕ) :
    let k := 2 * gap + 1
    let r₀ := (4 * k + 1) ^ (2 * gap)
    (∀ i : ℕ, (graph k (r₀ + i) 0).IsTree ∧ (graph k (r₀ + i) 0).IsBipartite ∧
      diffIndex (graph k (r₀ + i) 0) - (sumIndex (graph k (r₀ + i) 0) + 1) / 2 = gap) ∧
    (∀ i j : ℕ, i ≠ j → ¬ Nonempty (graph k (r₀ + i) 0 ≃g graph k (r₀ + j) 0)) := by
  intro k r₀
  constructor
  · intro i
    exact ⟨isTree _ _ _, bipartite _ _ _, gap_of_paired_grid gap _ (Nat.le_add_right r₀ i)⟩
  · intro i j hij ⟨e⟩
    have hcard := Fintype.card_congr e.toEquiv
    rw [vertex_card, vertex_card] at hcard
    have hpow : (r₀ + i + 1) ^ k = (r₀ + j + 1) ^ k := by omega
    have hk : k ≠ 0 := by dsimp [k]; omega
    have hbase : r₀ + i + 1 = r₀ + j + 1 := (Nat.pow_left_strictMono hk).injective hpow
    exact hij (by omega)

private theorem no_adj_of_sumIndex_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hs : sumIndex G = 0) (u v : V) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨f, _, hf⟩ := sumIndex_attained G
  have hmem := (mem_edgeSums G f (f u + f v)).2 ⟨u, v, hadj, rfl⟩
  have hpos := card_pos.mpr ⟨_, hmem⟩
  rw [hf, hs] at hpos
  exact (Nat.lt_irrefl 0) hpos

private theorem indices_eq_zero_of_no_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ∀ u v, ¬ G.Adj u v) :
    sumIndex G = 0 ∧ diffIndex G = 0 := by
  obtain ⟨f, _, hf⟩ := sumIndex_attained G
  obtain ⟨g, _, hg⟩ := diffIndex_attained G
  have hs : edgeSums G f = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
    obtain ⟨u, v, hadj, _⟩ := (mem_edgeSums G f t).mp ht
    exact h u v hadj
  have hd : edgeDiffs G g = ∅ := eq_empty_iff_forall_notMem.mpr fun d ht => by
    obtain ⟨u, v, hadj, _⟩ := (mem_edgeDiffs G g d).mp ht
    exact h u v hadj
  rw [hs, card_empty] at hf
  rw [hd, card_empty] at hg
  exact ⟨hf.symm, hg.symm⟩

/-- The necessary conditions on the sum index `m` and difference index `k`. -/
theorem bipartite_indices {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    (sumIndex G = 0 ∧ diffIndex G = 0) ∨
      (sumIndex G = 1 ∧ diffIndex G = 1) ∨
      (diffIndex G + 1 ≤ sumIndex G ∧ sumIndex G ≤ 2 * diffIndex G) := by
  by_cases hs₀ : sumIndex G = 0
  · exact Or.inl (indices_eq_zero_of_no_adj (no_adj_of_sumIndex_eq_zero hs₀))
  by_cases hs₁ : sumIndex G = 1
  · exact Or.inr (Or.inl ⟨hs₁, diffIndex_eq_one_of_sumIndex_eq_one hs₁⟩)
  have hdiff := diffIndex_le_sumIndex_sub_one hG (by omega)
  exact Or.inr (Or.inr ⟨by omega, sumIndex_le_twice_diffIndex hG⟩)

/-- Every admissible pair occurs on a finite bipartite tree. The edgeless witness
has one vertex. -/
theorem exists_bipartite_tree_indices {m k : ℕ}
    (h : (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) ∨ (k + 1 ≤ m ∧ m ≤ 2 * k)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ sumIndex G = m ∧ diffIndex G = k := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi⟩
  · let G := (⊥ : SimpleGraph (Fin 1))
    have htree : G.IsTree := SimpleGraph.IsTree.of_subsingleton
    exact ⟨Fin 1, inferInstance, G, htree, htree.isBipartite,
      indices_eq_zero_of_no_adj (fun _ _ h => h)⟩
  · have hs : sumIndex (graph 0 1 0) = 1 := paired_grid_sumIndex (by decide)
    exact ⟨Vertex 0 1 0, inferInstance, graph 0 1 0, isTree _ _ _, bipartite _ _ _,
      hs, diffIndex_eq_one_of_sumIndex_eq_one hs⟩
  · let r := (4 * k + 1) ^ (k - 1)
    let ell := m - k - 1
    have hsum : k + 1 + ell = m := by dsimp [ell]; omega
    refine ⟨Vertex k r ell, inferInstance, graph k r ell, isTree _ _ _, bipartite _ _ _, ?_⟩
    rw [← hsum]
    exact exact_indices (by omega) le_rfl (by dsimp [ell]; omega)

/-- Exact characterization of the attainable pairs on finite bipartite graphs. -/
theorem bipartite_indices_attainable_iff (m k : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ sumIndex G = m ∧ diffIndex G = k) ↔
      (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) ∨ (k + 1 ≤ m ∧ m ≤ 2 * k) := by
  constructor
  · rintro ⟨V, inst, G, hG, rfl, rfl⟩
    exact bipartite_indices hG
  · intro h
    obtain ⟨V, inst, G, _, hbip, hsum, hdiff⟩ := exists_bipartite_tree_indices h
    exact ⟨V, inst, G, hbip, hsum, hdiff⟩

end D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
