/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/RootedTreeFlow
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted Tree Flow for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.RootedTree

/-! The signed paths from nonroot right vertices to the root accumulate their
subtree sizes. The selected edge in each row carries an additional scale. -/

set_option autoImplicit false
open Finset SimpleGraph MatrixTransportation MatrixEhrhartZeta
open scoped Classical

open MatrixTransportation (sum_rows sum_cols)

namespace ThawinrakSquarefree

variable {L R : Type*} [Fintype L] [Fintype R]
variable {r : L → Option R → Prop} {P : Edge r → Prop}

noncomputable def pathMass (hT : (graph P).IsTree) : Flow r :=
  ∑ j : R, walkFlow (hT.connected.exists_isPath (.inr (some j)) root).choose

theorem pathMass_balance (hT : (graph P).IsTree) (v : L ⊕ Option R) :
    balance (pathMass hT) v =
      (∑ j : R, indicator v (.inr (some j))) - (Fintype.card R : ℤ) * indicator v root := by
  unfold pathMass
  rw [balance_sum]
  simp_rw [balance_walkFlow (graph_mono fun _ _ => trivial), sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]

omit [Fintype L] in
theorem pathMass_off_tree (hT : (graph P).IsTree) {e : Edge r} (he : ¬P e) :
    pathMass hT e = 0 := by
  simp only [pathMass, sum_apply]
  apply sum_eq_zero
  intro j _
  apply walkFlow_eq_zero_of_notMem
  intro h
  exact he ((graph_adj_edge P e).mp ((SimpleGraph.mem_edgeSet _).mp
    (((hT.connected.exists_isPath (.inr (some j)) root).choose).edges_subset_edgeSet h)))

theorem pathMass_row (hT : (graph P).IsTree) (u : L) : row (pathMass hT) u = 0 := by
  rw [row, pathMass_balance]
  simp [indicator, root]

theorem pathMass_col (hT : (graph P).IsTree) (j : R) :
    col (pathMass hT) (some j) = -1 := by
  rw [col, pathMass_balance]
  simp [indicator, root, sum_ite_eq]

theorem pathMass_root (hT : (graph P).IsTree) :
    col (pathMass hT) none = Fintype.card R := by
  rw [col, pathMass_balance]
  simp [indicator, root]

noncomputable def cutRights (P : Edge r → Prop) (e : Edge r) : Finset R :=
  (rightCut (graph P) e).eraseNone

omit [Fintype L] in
theorem mem_cutRights (e : Edge r) (j : R) :
    j ∈ cutRights P e ↔ ((graph P).deleteEdges {e.key}).Reachable e.left (.inr (some j)) := by
  simp [cutRights, rightCut]

theorem pathMass_cut (hT : (graph P).IsTree) {e : Edge r} (he : P e) :
    pathMass hT e = (cutRights P e).card -
      if towardChild P e then (Fintype.card R : ℤ) else 0 := by
  rw [forest_edge_eq_cut hT.isAcyclic (fun _ h => pathMass_off_tree hT h) he]
  let V := rightCut (graph P) e
  have hr : none ∈ V ↔ towardChild P e := by simp [V, rightCut, towardChild, root]
  have hsum : (∑ v ∈ V, col (pathMass hT) v) =
      -((cutRights P e).card : ℤ) + if towardChild P e then (Fintype.card R : ℤ) else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v => v = none)]
    have heq : V.filter (fun v => v ≠ none) = (cutRights P e).map Function.Embedding.some := by
      ext v
      cases v <;> simp [V, cutRights]
    rw [heq, sum_map]
    simp_rw [Function.Embedding.some_apply, pathMass_col, sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rw [sum_filter, sum_ite_eq', pathMass_root]
    by_cases h : towardChild P e <;> simp [h, hr, add_comm]
  change (∑ u ∈ leftCut (graph P) e, row (pathMass hT) u) -
    (∑ v ∈ V, col (pathMass hT) v) = _
  rw [hsum]
  simp only [pathMass_row, sum_const_zero]
  ring

/-- Each tree edge off the root side of its cut receives its right subtree
mass. Edges pointing to a right child have the complementary correction. -/
noncomputable def treeFlow (hT : (graph P).IsTree) : Flow r :=
  scale R • baseFlow P + pathMass hT

theorem treeFlow_off_tree (hT : (graph P).IsTree) {e : Edge r} (he : ¬P e) :
    treeFlow hT e = 0 := by
  simp [treeFlow, baseFlow, baseEdge, he, pathMass_off_tree hT he]

theorem treeFlow_row (hT : (graph P).IsTree)
    (hdeg : ∀ u, (incidentEdges P u).card ≤ 2) (u : L) :
    row (treeFlow hT) u = scale R := by
  change balance (scale R • baseFlow P + pathMass hT) (.inl u) = _
  rw [balance_add, balance_smul]
  change scale R * row (baseFlow P) u + row (pathMass hT) u = _
  simp [baseFlow_row hT (hdeg u), pathMass_row]

theorem treeFlow_col (hT : (graph P).IsTree) (j : R) :
    col (treeFlow hT) (some j) = scale R * ((leafChildren P j : ℤ) + 1) - 1 := by
  change -balance (scale R • baseFlow P + pathMass hT) (.inr (some j)) = _
  rw [balance_add, balance_smul, neg_add, ← mul_neg]
  change scale R * col (baseFlow P) (some j) + col (pathMass hT) (some j) = _
  simp [baseFlow_col hT, pathMass_col, sub_eq_add_neg]

/-- The cut counts give strictly positive flow on every tree edge. -/
theorem treeFlow_pos (hT : (graph P).IsTree)
    (hdeg : ∀ u, (incidentEdges P u).card ≤ 2) {e : Edge r} (he : P e) :
    0 < treeFlow hT e := by
  have hM : 0 < scale R := by unfold scale; omega
  change 0 < scale R * baseFlow P e + pathMass hT e
  rw [pathMass_cut hT he]
  by_cases hc : towardChild P e
  · simp [baseFlow, baseEdge, he, hc, scale]
    omega
  · by_cases hleaf : (incidentEdges P e.val.1).card = 1
    · simp [baseFlow, baseEdge, he, hc, hleaf]
      omega
    · have hp : 0 < (cutRights P e).card := by
        obtain ⟨p, _, hpc, hs | ⟨d, hd, hdc, _⟩⟩ :=
          incident_shape hT e.val.1 (hdeg e.val.1)
        · exact (hleaf (by simp [hs])).elim
        · have hne : d ≠ e := fun h => hc (h ▸ hdc)
          obtain ⟨hdP, hdu⟩ := (mem_incidentEdges e.val.1 d).mp hd
          obtain ⟨j, hj⟩ : ∃ j, d.val.2 = some j := Option.ne_none_iff_exists'.mp
            (child_ne_root hT hdP hdc)
          have hadj : ((graph P).deleteEdges {e.key}).Adj d.left d.right :=
            deleteEdges_adj.mpr ⟨(graph_adj_edge P d).mpr hdP,
              fun hk => hne (Edge.key_injective (Set.mem_singleton_iff.mp hk))⟩
          apply card_pos.mpr
          refine ⟨j, (mem_cutRights e j).mpr ?_⟩
          simpa [Edge.left, Edge.right, hdu, hj] using hadj.reachable
      simp [baseFlow, baseEdge, he, hc, hleaf]
      exact card_pos.mp hp

theorem treeFlow_support (hT : (graph P).IsTree)
    (hdeg : ∀ u, (incidentEdges P u).card ≤ 2) : support (treeFlow hT) = graph P := by
  apply le_antisymm
  · apply graph_mono
    intro e h
    by_contra hn
    rw [treeFlow_off_tree hT hn] at h
    exact (lt_irrefl _ h)
  · exact graph_mono fun _ => treeFlow_pos hT hdeg

variable {C : Type*} [Fintype C]

theorem treeFlow_feasible {q : C → R → Prop} {P : Edge (augmented q) → Prop}
    (hT : (graph P).IsTree) (hdeg : ∀ u, (incidentEdges P u).card ≤ 2) :
    Feasible (fun _ => scale R) (columns (C := C) (leafChildren P)) (treeFlow hT) := by
  refine ⟨fun e => ?_, treeFlow_row hT hdeg, ?_⟩
  · by_cases he : P e
    · exact (treeFlow_pos hT hdeg he).le
    · rw [treeFlow_off_tree hT he]
  · rintro (_ | j)
    · have htotal : ∑ v, col (treeFlow hT) v = ∑ u, row (treeFlow hT) u :=
        (sum_cols _).trans (sum_rows _).symm
      rw [Fintype.sum_option] at htotal
      simp_rw [treeFlow_row hT hdeg, treeFlow_col hT] at htotal
      simp only [Fintype.card_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_add,
        sum_sub_distrib, ← mul_sum, sum_add_distrib, mul_one] at htotal
      simp only [columns]
      linarith only [htotal]
    · exact treeFlow_col hT j

end ThawinrakSquarefree

