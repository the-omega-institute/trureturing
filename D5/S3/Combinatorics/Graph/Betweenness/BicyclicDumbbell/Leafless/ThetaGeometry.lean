/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaGeometry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish distance relations in theta graphs. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaSymmetry

open SimpleGraph Finset
open scoped Sym2

namespace MostafaTheta

variable {V : Type*} {G : SimpleGraph V} {u v : V}

theorem path_length_pos (huv : u ≠ v) (p : G.Walk u v) : 0 < p.length :=
  Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)

theorem first_edge_mem (huv : u ≠ v) (p : G.Walk u v) : s(u, p.snd) ∈ p.edgeSet :=
  p.mk_mem_edges_iff_exists.mpr ⟨0, path_length_pos huv p, by simp [Walk.snd]⟩

theorem interior_avoids_other {p q : G.Path u v}
    (hmeet : ∀ x, x ∈ p.val.support → x ∈ q.val.support → x = u ∨ x = v)
    (i : ℕ) (hi : 0 < i) (hil : i < p.val.length) :
    p.val.getVert i ∉ q.val.support := by
  intro h
  exact (hmeet _ (p.val.getVert_mem_support i) h).elim
    (getVert_ne_start_of_index p.property hi hil.le)
    (getVert_ne_end_of_index p.property hil)

/-- Any edge incident to an interior vertex belongs to that vertex's path. -/
theorem edge_mem_path_of_interior {I : Type*} (P : I → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    {k : I} {x y : V} (hs : x ∈ (P k).val.support) (hu : x ≠ u) (hv : x ≠ v)
    (hxy : G.Adj x y) : s(x, y) ∈ (P k).val.edgeSet := by
  obtain ⟨l, hl⟩ := hcover s(x, y) hxy
  have hkl : k = l := by
    by_contra hne
    exact (hmeet _ _ hne _ hs ((P l).val.fst_mem_support_of_mem_edges hl)).elim hu hv
  rwa [hkl]

/-- A path whose first neighbor is adjacent to its end along the path has length two. -/
theorem length_eq_two_of_snd_end_edge (huv : u ≠ v) (q : G.Path u v)
    (h : s(q.val.snd, v) ∈ q.val.edgeSet) : q.val.length = 2 := by
  let p := q.val
  have he : s(v, p.snd) ∈ p.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact h
  have hpen : p.penultimate = p.snd := by
    simpa using (q.property.reverse.mk_start_mem_edges_iff.mp he).1.symm
  have hpos := path_length_pos huv p
  have heq : p.length - 1 = 1 :=
    q.property.getVert_injOn (Nat.sub_le p.length 1)
      (show 1 ≤ p.length from hpos) hpen
  change p.length = 2
  omega

/-- The first vertices of two other paths are nonadjacent unless their lengths
are one and two. -/
theorem not_adj_first_of_not_one_two {I : Type*} (P : I → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hdisj : ∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet) (huv : u ≠ v)
    {k l : I} (hkl : k ≠ l)
    (h12 : ¬ ((P k).val.length = 1 ∧ (P l).val.length = 2))
    (h21 : ¬ ((P l).val.length = 1 ∧ (P k).val.length = 2)) :
    ¬ G.Adj (P k).val.snd (P l).val.snd := by
  have hpos (i : I) := path_length_pos huv (P i).val
  have hne (i : I) : (P i).val.snd ≠ u :=
    ((P i).val.adj_snd (Walk.not_nil_of_ne huv)).ne.symm
  have hl_one (i : I) (h : (P i).val.length = 1) : (P i).val.snd = v :=
    (P i).val.getVert_of_length_le h.le
  intro hadj
  by_cases hk : (P k).val.length = 1
  · have hl : 1 < (P l).val.length := by
      by_contra! hl
      have he : s(u, v) ∈ (P k).val.edgeSet := by
        simpa only [hl_one k hk] using first_edge_mem huv (P k).val
      have hf : s(u, v) ∈ (P l).val.edgeSet := by
        simpa only [hl_one l (by have := hpos l; omega)] using first_edge_mem huv (P l).val
      exact Set.disjoint_left.mp (hdisj k l hkl) he hf
    rw [hl_one k hk] at hadj
    exact h12 ⟨hk, length_eq_two_of_snd_end_edge huv (P l) (edge_mem_path_of_interior P hmeet hcover
      ((P l).val.getVert_mem_support 1) (hne l) (getVert_ne_end_of_index (P l).property hl)
      hadj.symm)⟩
  · have hk' : 1 < (P k).val.length := by have := hpos k; omega
    have hedge := edge_mem_path_of_interior P hmeet hcover
      ((P k).val.getVert_mem_support 1) (hne k) (getVert_ne_end_of_index (P k).property hk') hadj
    by_cases hl : (P l).val.length = 1
    · rw [hl_one l hl] at hedge
      exact h21 ⟨hl, length_eq_two_of_snd_end_edge huv (P k) hedge⟩
    · have hl' : 1 < (P l).val.length := by have := hpos l; omega
      exact (hmeet l k hkl.symm _ ((P l).val.getVert_mem_support 1)
        ((P k).val.snd_mem_support_of_mem_edges hedge)).elim (hne l)
        (getVert_ne_end_of_index (P l).property hl')

end MostafaTheta
