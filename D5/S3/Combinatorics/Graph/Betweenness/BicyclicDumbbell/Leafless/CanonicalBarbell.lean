/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/CanonicalBarbell
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Construct the triangle barbell at each admissible order. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellGamma
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph MostafaBarbell MostafaSpearmanGraph MostafaPerfectReversal
open scoped Sym2

namespace MostafaLeafless

/-- The order-`n` path with chords from 0 to 2 and from `n-3` to `n-1`. -/
def canonicalBarbell (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b :=
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
    (a.val + 3 = n ∧ b.val + 1 = n) ∨ (b.val + 3 = n ∧ a.val + 1 = n)
  symm := ⟨by intro a b; tauto⟩
  loopless := ⟨by intro a; omega⟩

instance (n : ℕ) : DecidableRel (canonicalBarbell n).Adj := fun a b => by
  change Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
    (a.val + 3 = n ∧ b.val + 1 = n) ∨ (b.val + 3 = n ∧ a.val + 1 = n))
  infer_instance

theorem canonical_adj {n : ℕ} {a b : Fin n} :
    (canonicalBarbell n).Adj a b ↔
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
    (a.val + 3 = n ∧ b.val + 1 = n) ∨ (b.val + 3 = n ∧ a.val + 1 = n) := Iff.rfl

private theorem pathGraph_le_canonical (n : ℕ) : pathGraph n ≤ canonicalBarbell n := by
  intro a b h
  rw [pathGraph_adj] at h
  exact canonical_adj.mpr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))

private def ascend {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) :
    (pathGraph n).Walk a b :=
  if he : a = b then he ▸ Walk.nil
  else
    let next : Fin n := ⟨a.val + 1, by have := b.isLt; have := Fin.val_ne_of_ne he; omega⟩
    .cons (pathGraph_adj.mpr (Or.inl rfl))
      (ascend next b (by have := Fin.val_ne_of_ne he; dsimp [next]; omega))
termination_by b.val - a.val
decreasing_by
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne (by assumption)
  omega

private theorem mem_ascend_support {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) (x : Fin n) :
    x ∈ (ascend a b h).support ↔ a.val ≤ x.val ∧ x.val ≤ b.val := by
  rw [ascend]
  split
  · next he =>
      subst b
      simp [Fin.ext_iff, Nat.le_antisymm_iff, and_comm]
  · next he =>
      rw [Walk.support_cons, List.mem_cons, mem_ascend_support]
      simp only [Fin.ext_iff]
      omega
termination_by b.val - a.val
decreasing_by
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne (by assumption)
  omega

private theorem ascend_isPath {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) :
    (ascend a b h).IsPath := by
  rw [ascend]
  split
  · next he =>
      subst b
      exact Walk.IsPath.nil
  · next he =>
      apply Walk.IsPath.cons (ascend_isPath _ _ _)
      rw [mem_ascend_support]
      change ¬ (a.val + 1 ≤ a.val ∧ a.val ≤ b.val)
      omega
termination_by b.val - a.val
decreasing_by
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne (by assumption)
  omega

private theorem mem_ascend_edges {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) (x y : Fin n) :
    s(x, y) ∈ (ascend a b h).edgeSet ↔
      (a.val ≤ x.val ∧ x.val + 1 = y.val ∧ y.val ≤ b.val) ∨
      (a.val ≤ y.val ∧ y.val + 1 = x.val ∧ x.val ≤ b.val) := by
  rw [ascend]
  split
  · next he =>
      subst b
      simp only [Walk.edgeSet_nil, Set.mem_empty_iff_false, false_iff]
      omega
  · next he =>
      rw [Walk.edgeSet_cons, Set.mem_insert_iff, mem_ascend_edges]
      simp only [Sym2.eq_iff, Fin.ext_iff]
      omega
termination_by b.val - a.val
decreasing_by
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne (by assumption)
  omega

private def triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.Walk a a :=
  .cons hab (.cons hbc (.cons hca .nil))

private theorem triangle_isCycle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (triangle hab hbc hca).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · simp [triangle, hbc.ne, hca.ne, hab.ne']
  · exact le_rfl

theorem canonicalBarbell_connected {n : ℕ} (hn : 10 ≤ n) : (canonicalBarbell n).Connected :=
  (connected_pathGraph.mpr (by omega : n ≠ 0)).mono (pathGraph_le_canonical n)

set_option maxHeartbeats 800000 in
/-- The two chords close the end triangles, and the middle segment is the connector. -/
theorem canonicalBarbell_triangle {n : ℕ} (hn : 10 ≤ n) :
    ∃ u v, TriangleBarbell (canonicalBarbell n) u v := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let u : Fin n := ⟨2, by omega⟩
  let v : Fin n := ⟨n - 3, by omega⟩
  let d : Fin n := ⟨n - 2, by omega⟩
  let e : Fin n := ⟨n - 1, by omega⟩
  have hub : (canonicalBarbell n).Adj u b := canonical_adj.mpr (by simp [u, b])
  have hba : (canonicalBarbell n).Adj b a := canonical_adj.mpr (by simp [b, a])
  have hau : (canonicalBarbell n).Adj a u := canonical_adj.mpr (by simp [a, u])
  have hvd : (canonicalBarbell n).Adj v d := canonical_adj.mpr (by simp [v, d]; omega)
  have hde : (canonicalBarbell n).Adj d e := canonical_adj.mpr (by simp [d, e]; omega)
  have hev : (canonicalBarbell n).Adj e v := canonical_adj.mpr (by simp [e, v]; omega)
  have huv : u.val ≤ v.val := by simp [u, v]; omega
  let p := (ascend u v huv).mapLe (pathGraph_le_canonical n)
  have hp : p.IsPath := (ascend_isPath u v huv).mapLe _
  refine ⟨u, v, triangle hub hba hau, triangle hvd hde hev, ⟨p, hp⟩,
    triangle_isCycle hub hba hau, triangle_isCycle hvd hde hev, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro x
    simp only [triangle, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false, Fin.ext_iff]
    dsimp [a, b, u, v, d, e]
    omega
  · intro x
    change x ∈ (triangle hub hba hau).support → x ∈ p.support → x = u
    simp only [p, Walk.support_mapLe_eq_support, mem_ascend_support, triangle, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    dsimp [a, b, u, v]
    omega
  · intro x
    change x ∈ (triangle hvd hde hev).support → x ∈ p.support → x = v
    simp only [p, Walk.support_mapLe_eq_support, mem_ascend_support, triangle, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    dsimp [v, d, e, u]
    omega
  · apply Set.ext
    rintro ⟨x, y⟩
    change s(x, y) ∈ (triangle hub hba hau).edgeSet ∪
      (triangle hvd hde hev).edgeSet ∪ p.edgeSet ↔ s(x, y) ∈ (canonicalBarbell n).edgeSet
    simp only [Set.mem_union, p, Walk.edgeSet_mapLe_eq_edgeSet, mem_ascend_edges, triangle,
      Walk.edgeSet_cons, Walk.edgeSet_nil, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
      SimpleGraph.mem_edgeSet, canonical_adj, Sym2.eq_iff, Fin.ext_iff]
    dsimp [a, b, u, v, d, e]
    omega

end MostafaLeafless
