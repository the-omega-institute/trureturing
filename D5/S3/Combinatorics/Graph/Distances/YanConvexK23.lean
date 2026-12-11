/- GID: D5/S3/Combinatorics/Graph/Distances/YanConvexK23
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanConvexK23
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.Tuple.Basic]
   utility: none
   digest: Induced K₂,₃ copies are convex in connected induced-K₂,₄-free graphs with a medico vertex. -/

import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Convex induced K₂,₃

This is the induced K₂,₃ branch of Problem 5.2 in Yan, Xie, Huang, and Xu,
arXiv:2612.06800v1. Convexity is closure under the ambient shortest-path
intervals from §2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.YanConvexK23

open SimpleGraph
open D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
open MedicoPartialCube (same_rank_nonadj_of_medico)

variable {V : Type*} {G : SimpleGraph V}

private theorem adj_rank_step (hconn : G.Connected) {μ x y : V} (hμ : Medico G μ)
    (hxy : G.Adj x y) :
    G.dist μ x + 1 = G.dist μ y ∨ G.dist μ y + 1 = G.dist μ x := by
  have hne : G.dist μ x ≠ G.dist μ y :=
    fun h => same_rank_nonadj_of_medico hconn hμ h hxy
  have hforward := hconn.dist_triangle (u := μ) (v := x) (w := y)
  have hbackward := hconn.dist_triangle (u := μ) (v := y) (w := x)
  rw [dist_eq_one_iff_adj.mpr hxy] at hforward
  rw [dist_eq_one_iff_adj.mpr hxy.symm] at hbackward
  omega

private theorem dist_le_two_of_common_neighbor (hconn : G.Connected) {a b p : V}
    (hap : G.Adj a p) (hbp : G.Adj b p) : G.dist a b ≤ 2 := by
  have h := hconn.dist_triangle (u := a) (v := p) (w := b)
  rw [dist_eq_one_iff_adj.mpr hap, dist_eq_one_iff_adj.mpr hbp.symm] at h
  exact h

private theorem lower_common_neighbors_eq (hconn : G.Connected) {μ a b p q : V}
    (hμ : Medico G μ) (hab : a ≠ b) (habRank : G.dist μ a = G.dist μ b)
    (hap : G.Adj a p) (hbp : G.Adj b p) (haq : G.Adj a q) (hbq : G.Adj b q)
    (hpRank : G.dist μ p + 1 = G.dist μ a)
    (hqRank : G.dist μ q + 1 = G.dist μ a) : p = q := by
  have hd : G.dist a b = 2 := by
    have hlo := hconn.one_lt_dist_of_ne_of_not_adj hab
      (same_rank_nonadj_of_medico hconn hμ habRank)
    have hhi := dist_le_two_of_common_neighbor hconn hap hbp
    omega
  have hμa : μ ≠ a := by
    intro h
    rw [← h, SimpleGraph.dist_self] at hpRank
    omega
  have hμb : μ ≠ b := by
    intro h
    rw [← h, SimpleGraph.dist_self] at habRank
    omega
  have median_of_lower {w : V} (haw : G.Adj a w) (hbw : G.Adj b w)
      (hw : G.dist μ w + 1 = G.dist μ a) : Median G μ a b w := by
    have hawDist := dist_eq_one_iff_adj.mpr haw
    have hwaDist := dist_eq_one_iff_adj.mpr haw.symm
    have hwbDist := dist_eq_one_iff_adj.mpr hbw.symm
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Between, hwaDist] using hw
    · simpa only [Between, hwbDist] using hw.trans habRank
    · simp only [Between, hawDist, hwbDist, hd]
  obtain ⟨m, _, huniq⟩ := hμ hμa hμb hab
  exact (huniq p (median_of_lower hap hbp hpRank)).trans
    (huniq q (median_of_lower haq hbq hqRank)).symm

/-- Two distinct vertices at the same rank have at most one common
neighbor at each rank. For neighbors above them, apply lower-neighbor
uniqueness with the two pairs interchanged. -/
private theorem common_neighbors_eq_of_same_rank (hconn : G.Connected) {μ a b p q : V}
    (hμ : Medico G μ) (hab : a ≠ b) (habRank : G.dist μ a = G.dist μ b)
    (hpqRank : G.dist μ p = G.dist μ q)
    (hap : G.Adj a p) (hbp : G.Adj b p) (haq : G.Adj a q) (hbq : G.Adj b q) : p = q := by
  rcases adj_rank_step hconn hμ hap with hpAbove | hpBelow
  · by_contra hpq
    apply hab
    exact lower_common_neighbors_eq hconn hμ hpq hpqRank
      hap.symm haq.symm hbp.symm hbq.symm hpAbove (by omega)
  · exact lower_common_neighbors_eq hconn hμ hab habRank hap hbp haq hbq hpBelow (by omega)

/-- An outside common neighbor in the same rank as the three right vertices
extends the induced copy to an induced K₂,₄. -/
private theorem induced_k24_of_extra_neighbor (hconn : G.Connected) {μ z : V}
    (hμ : Medico G μ) (e : completeBipartiteGraph (Fin 2) (Fin 3) ↪g G)
    (hz : z ∉ Set.range e) (hzAdj : ∀ i : Fin 2, G.Adj (e (.inl i)) z)
    (hzRank : ∀ j : Fin 3, G.dist μ (e (.inr j)) = G.dist μ z) :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsIndContained G := by
  let left (i : Fin 2) : V := e (.inl i)
  let right (j : Fin 3) : V := e (.inr j)
  let right' : Fin 4 → V := Fin.cons z right
  let f : Fin 2 ⊕ Fin 4 → V := Sum.elim left right'
  have right'_inj : Function.Injective right' := by
    apply Fin.cons_injective_of_injective (x₀ := z) (x := right)
    · rintro ⟨j, hj⟩
      exact hz ⟨.inr j, hj⟩
    · intro i j h
      exact Sum.inr.inj (e.injective h)
  have cross (i : Fin 2) (j : Fin 4) : G.Adj (left i) (right' j) := by
    cases j using Fin.cases with
    | zero => simpa only [right', Fin.cons_zero] using hzAdj i
    | succ j =>
      simpa only [right', Fin.cons_succ, left, right] using
        (e.map_adj_iff (v := .inl i) (w := .inr j)).mpr
          (by simp [completeBipartiteGraph_adj])
  have rank_eq (j : Fin 4) : G.dist μ (right' j) = G.dist μ z := by
    cases j using Fin.cases with
    | zero => simp only [right', Fin.cons_zero]
    | succ j => simpa only [right', Fin.cons_succ, right] using hzRank j
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Sum.inl.inj (e.injective hxy))
      | inr j => exact ((cross i j).ne hxy).elim
    | inr i =>
      cases y with
      | inl j => exact ((cross j i).ne' hxy).elim
      | inr j => exact congrArg Sum.inr (right'_inj hxy)
  · intro x y
    change G.Adj (f x) (f y) ↔ (completeBipartiteGraph (Fin 2) (Fin 4)).Adj x y
    cases x with
    | inl i =>
      cases y with
      | inl j => exact e.map_adj_iff (v := .inl i) (w := .inl j)
      | inr j => simpa [f, completeBipartiteGraph_adj] using cross i j
    | inr i =>
      cases y with
      | inl j => simpa [f, completeBipartiteGraph_adj] using (cross j i).symm
      | inr j =>
        have h := same_rank_nonadj_of_medico hconn hμ ((rank_eq i).trans (rank_eq j).symm)
        simpa [f, completeBipartiteGraph_adj] using h

/-- In a finite connected graph with a medico root and no induced K₂,₄,
every induced K₂,₃ has a vertex image closed under ambient intervals. -/
theorem convex_range_of_induced_k23 [Finite V] (hconn : G.Connected)
    {μ : V} (hμ : Medico G μ)
    (hNoK24 : ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsIndContained G)
    (e : completeBipartiteGraph (Fin 2) (Fin 3) ↪g G) :
    ∀ ⦃x y z : V⦄, x ∈ Set.range e → y ∈ Set.range e → Between G x z y →
      z ∈ Set.range e := by
  classical
  let left (i : Fin 2) : V := e (.inl i)
  let right (j : Fin 3) : V := e (.inr j)
  have cross (i : Fin 2) (j : Fin 3) : G.Adj (left i) (right j) :=
    (e.map_adj_iff (v := .inl i) (w := .inr j)).mpr (by simp [completeBipartiteGraph_adj])
  have left_ne : left 0 ≠ left 1 :=
    fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
  have right_ne {i j : Fin 3} (hij : i ≠ j) : right i ≠ right j :=
    fun h => hij (Sum.inr.inj (e.injective h))
  -- A common rank on the left would give three distinct vertices in two ranks.
  have left_rank_ne : G.dist μ (left 0) ≠ G.dist μ (left 1) := by
    intro hleft
    have right_rank_ne {i j : Fin 3} (hij : i ≠ j) :
        G.dist μ (right i) ≠ G.dist μ (right j) :=
      fun h => right_ne hij (common_neighbors_eq_of_same_rank hconn hμ left_ne hleft h
        (cross 0 i) (cross 1 i) (cross 0 j) (cross 1 j))
    have h01 := right_rank_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := right_rank_ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 := right_rank_ne (by decide : (1 : Fin 3) ≠ 2)
    have hr0 := adj_rank_step hconn hμ (cross 0 0)
    have hr1 := adj_rank_step hconn hμ (cross 0 1)
    have hr2 := adj_rank_step hconn hμ (cross 0 2)
    omega
  have right_rank {z : V} (hz0 : G.Adj (left 0) z) (hz1 : G.Adj (left 1) z) :
      G.dist μ z = G.dist μ (right 0) := by
    have hz0Step := adj_rank_step hconn hμ hz0
    have hz1Step := adj_rank_step hconn hμ hz1
    have hr0Step := adj_rank_step hconn hμ (cross 0 0)
    have hr1Step := adj_rank_step hconn hμ (cross 1 0)
    omega
  have left_closed {z : V} (hz : ∀ i, G.Adj (left i) z) : z ∈ Set.range e := by
    by_contra hzOutside
    refine hNoK24 (induced_k24_of_extra_neighbor hconn hμ e hzOutside hz ?_)
    intro j
    exact (right_rank (cross 0 j) (cross 1 j)).trans (right_rank (hz 0) (hz 1)).symm
  have right_closed {i j : Fin 3} (hij : i ≠ j) {z : V}
      (hiz : G.Adj (right i) z) (hjz : G.Adj (right j) z) : z ∈ Set.range e := by
    have hsame : G.dist μ (right i) = G.dist μ (right j) :=
      (right_rank (cross 0 i) (cross 1 i)).trans (right_rank (cross 0 j) (cross 1 j)).symm
    have hzRank : G.dist μ z = G.dist μ (left 0) ∨ G.dist μ z = G.dist μ (left 1) := by
      have hzStep := adj_rank_step hconn hμ hiz
      have h0Step := adj_rank_step hconn hμ (cross 0 i).symm
      have h1Step := adj_rank_step hconn hμ (cross 1 i).symm
      omega
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, G.dist μ z = G.dist μ (left k) :=
      hzRank.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
    have hz := common_neighbors_eq_of_same_rank hconn hμ (right_ne hij) hsame hk
      hiz hjz (cross k i).symm (cross k j).symm
    exact ⟨.inl k, hz.symm⟩
  intro x y z hx hy hz
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  by_cases hza : z = e a
  · subst z
    exact ⟨a, rfl⟩
  by_cases hzb : z = e b
  · subst z
    exact ⟨b, rfl⟩
  have hzaPos := hconn.pos_dist_of_ne (Ne.symm hza)
  have hzbPos := hconn.pos_dist_of_ne hzb
  change G.dist (e a) z + G.dist z (e b) = G.dist (e a) (e b) at hz
  have hab : a ≠ b := by
    intro h
    subst b
    rw [SimpleGraph.dist_self] at hz
    omega
  have habNonadj : ¬ G.Adj (e a) (e b) := by
    intro h
    rw [dist_eq_one_iff_adj.mpr h] at hz
    omega
  have common_of_short (h : G.dist (e a) (e b) ≤ 2) :
      G.Adj (e a) z ∧ G.Adj (e b) z := by
    have hzaOne : G.dist (e a) z = 1 := by omega
    have hzbOne : G.dist z (e b) = 1 := by omega
    exact ⟨dist_eq_one_iff_adj.mp hzaOne, (dist_eq_one_iff_adj.mp hzbOne).symm⟩
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
      obtain ⟨hiz, hjz⟩ :=
        common_of_short (dist_le_two_of_common_neighbor hconn (cross i 0) (cross j 0))
      apply left_closed
      intro k
      have hk : k = i ∨ k = j := by
        simp only [Fin.ext_iff] at hij ⊢
        have hi := i.isLt
        have hj := j.isLt
        have hk := k.isLt
        omega
      rcases hk with rfl | rfl
      · exact hiz
      · exact hjz
    | inr j => exact (habNonadj (cross i j)).elim
  | inr i =>
    cases b with
    | inl j => exact (habNonadj (cross j i).symm).elim
    | inr j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
      obtain ⟨hiz, hjz⟩ :=
        common_of_short (dist_le_two_of_common_neighbor hconn (cross 0 i).symm (cross 0 j).symm)
      exact right_closed hij hiz hjz

end D5.S3.Combinatorics.Graph.Distances.YanConvexK23
