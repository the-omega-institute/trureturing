/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/MetricBridge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: MetricBridge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.Geometry
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
namespace PinedaMetric

open PinedaGeometry

variable {V : Type*} {G : SimpleGraph V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

include hw in
theorem d_nonneg (x y : V) : 0 ≤ treeDist ht w x y :=
  walkLength_nonneg w hw _

include hw in
@[simp] theorem d_self (x : V) : treeDist ht w x x = 0 :=
  (treeDist_eq_zero_iff ht w hw).2 rfl

theorem d_adj {x y : V} (h : G.Adj x y) : treeDist ht w x y = w s(x,y) := by
  rw [treeDist_eq ht w (Walk.IsPath.cons (h := h) Walk.IsPath.nil (by simpa using h.ne))]
  simp

/-- The side of an edge obtained by deleting that actual edge. -/
def Side (x y z : V) : Prop := (G.deleteEdges {s(x,y)}).Reachable x z

include ht in
theorem side_exclusive {x y z : V} (h : G.Adj x y)
    (hx : Side (G := G) x y z) (hy : Side (G := G) y x z) : False := by
  have hb := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) h)
  apply hb
  exact hx.trans (by simpa only [Side, Sym2.eq_swap] using hy.symm)

theorem side_distance {x y z : V} (h : G.Adj x y)
    (hr : Side (G := G) x y z) : treeDist ht w y z = w s(x,y) + treeDist ht w x z := by
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
  classical
  have ha : s(x,y) ∉ p.bypass.edges := fun hm => hp (p.edges_bypass_sublist_edges.subset hm)
  have hn : y ∉ p.bypass.support := fun hy =>
    ha (adj_on_walk_mem_edges ht p.bypass.start_mem_support hy h)
  rw [treeDist_eq ht w (p.bypass_isPath.cons (h := h.symm) hn), walkLength_cons,
    treeDist_eq ht w p.bypass_isPath, show s(y,x) = s(x,y) from Sym2.eq_swap]

include ht in
theorem side_cover {x y z : V} (_h : G.Adj x y) :
    Side (G := G) x y z ∨ Side (G := G) y x z := by
  classical
  have aux (p : G.Walk x z) (hp : p.IsPath) :
      Side (G := G) x y z ∨ Side (G := G) y x z := by
    by_cases hm : s(x,y) ∈ p.edges
    · have hfirst := hp.eq_snd_of_mem_edges hm
      cases p with
      | nil => simp at hm
      | @cons _ v _ he p =>
        have hv : v = y := by simpa using hfirst.symm
        subst v
        right
        apply reachable_deleteEdges_iff_exists_walk.mpr
        refine ⟨p, ?_⟩
        have hn : s(x,y) ∉ p.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
        rwa [show s(y,x) = s(x,y) from Sym2.eq_swap]
    · exact Or.inl (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hm⟩)
  exact aux (treeWalk ht x z) (treeWalk_isPath ht x z)

theorem same_side_of_adj {x y a b : V} (h : G.Adj a b)
    (hne : s(a,b) ≠ s(x,y)) :
    Side (G := G) x y a ↔ Side (G := G) x y b := by
  have hdel : (G.deleteEdges {s(x,y)}).Adj a b :=
    deleteEdges_adj.mpr ⟨h, by simpa using hne⟩
  exact ⟨fun ha => ha.trans hdel.reachable, fun hb => hb.trans hdel.symm.reachable⟩

/-- A closed oriented edge interval, evaluated by distance to a graph vertex. -/
noncomputable def edgeProfile (x y : V) (t : ℝ) (z : V) : ℝ :=
  min (t + treeDist ht w x z) (w s(x,y) - t + treeDist ht w y z)

/-- Vertex coordinates in the same finite product of real lines. -/
noncomputable def vertexProfile (x : V) : V → ℝ := treeDist ht w x

theorem edgeProfile_side {x y z : V} (h : G.Adj x y) {t : ℝ}
    (htl : t ≤ w s(x,y)) (hs : Side (G := G) x y z) :
    edgeProfile ht w x y t z = t + treeDist ht w x z := by
  unfold edgeProfile
  rw [side_distance ht w h hs, min_eq_left]
  linarith

theorem edgeProfile_reverse (x y : V) (t : ℝ) :
    edgeProfile ht w y x (w s(x,y) - t) = edgeProfile ht w x y t := by
  funext z
  unfold edgeProfile
  rw [show s(y,x) = s(x,y) from Sym2.eq_swap, min_comm]
  congr 1
  ring

theorem edgeProfile_side_other {x y z : V} (h : G.Adj x y) {t : ℝ}
    (ht0 : 0 ≤ t) (hs : Side (G := G) y x z) :
    edgeProfile ht w x y t z = w s(x,y) - t + treeDist ht w y z := by
  rw [← edgeProfile_reverse ht w x y t]
  apply edgeProfile_side ht w h.symm _ hs
  rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
  linarith

include hw in
theorem edgeProfile_at_start {x y : V} (h : G.Adj x y) {t : ℝ}
    (htl : t ≤ w s(x,y)) : edgeProfile ht w x y t x = t := by
  rw [edgeProfile_side ht w h htl (Reachable.rfl), d_self ht w hw, add_zero]

include hw in
theorem edgeProfile_at_end {x y : V} (h : G.Adj x y) {t : ℝ}
    (ht0 : 0 ≤ t) : edgeProfile ht w x y t y = w s(x,y) - t := by
  rw [edgeProfile_side_other ht w h ht0 (Reachable.rfl), d_self ht w hw, add_zero]

include hw in
theorem edgeProfile_zero {x y : V} (h : G.Adj x y) :
    edgeProfile ht w x y 0 = vertexProfile ht w x := by
  funext z
  unfold edgeProfile vertexProfile
  rw [zero_add, sub_zero, min_eq_left]
  simpa only [d_adj ht w h] using treeDist_triangle ht w hw x y z

include hw in
theorem edgeProfile_length {x y : V} (h : G.Adj x y) :
    edgeProfile ht w x y (w s(x,y)) = vertexProfile ht w y := by
  have he := edgeProfile_reverse ht w y x 0
  rw [sub_zero, show s(y,x) = s(x,y) from Sym2.eq_swap] at he
  rw [he]
  exact edgeProfile_zero ht w hw h.symm

section Metric
variable [Fintype V]

include hw in
theorem dist_vertexProfile (x y : V) :
    dist (vertexProfile ht w x) (vertexProfile ht w y) = treeDist ht w x y := by
  apply le_antisymm
  · apply (dist_pi_le_iff (d_nonneg ht w hw x y)).2
    intro z
    rw [Real.dist_eq, abs_le]
    dsimp only [vertexProfile]
    have h₁ := treeDist_triangle ht w hw x y z
    have h₂ := treeDist_triangle ht w hw y x z
    rw [treeDist_symm ht w x y] at h₂
    constructor <;> linarith
  · calc
      treeDist ht w x y = dist (vertexProfile ht w x y) (vertexProfile ht w y y) := by
        simp only [vertexProfile, d_self ht w hw, Real.dist_eq, sub_zero]
        exact (abs_of_nonneg (d_nonneg ht w hw x y)).symm
      _ ≤ _ := dist_le_pi_dist _ _ y

include hw in
theorem dist_same_edge {x y : V} (h : G.Adj x y)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ w s(x,y))
    (ht0 : 0 ≤ t) (htt : t ≤ w s(x,y)) :
    dist (edgeProfile ht w x y s) (edgeProfile ht w x y t) = |s-t| := by
  apply le_antisymm
  · apply (dist_pi_le_iff (abs_nonneg _)).2
    intro z
    rcases side_cover ht h (z := z) with hz | hz
    · rw [edgeProfile_side ht w h hst hz, edgeProfile_side ht w h htt hz,
        Real.dist_eq]
      ring_nf
      exact le_rfl
    · rw [edgeProfile_side_other ht w h hs0 hz, edgeProfile_side_other ht w h ht0 hz,
        Real.dist_eq, show w s(x,y) - s + treeDist ht w y z -
          (w s(x,y) - t + treeDist ht w y z) = -(s - t) by ring, abs_neg]
  · have he := dist_le_pi_dist (edgeProfile ht w x y s) (edgeProfile ht w x y t) x
    rwa [edgeProfile_at_start ht w hw h hst, edgeProfile_at_start ht w hw h htt,
      Real.dist_eq] at he

include hw in
theorem dist_edge_vertex_of_side {x y z : V} (h : G.Adj x y) {t : ℝ}
    (ht0 : 0 ≤ t) (htt : t ≤ w s(x,y)) (hz : Side (G := G) x y z) :
    dist (edgeProfile ht w x y t) (vertexProfile ht w z) = t + treeDist ht w x z := by
  apply le_antisymm
  · have he := dist_same_edge ht w hw h ht0 htt (le_refl (0 : ℝ)) (hw _ h).le
    rw [edgeProfile_zero ht w hw h, sub_zero, abs_of_nonneg ht0] at he
    exact (dist_triangle _ (vertexProfile ht w x) _).trans
      (by rw [he, dist_vertexProfile ht w hw])
  · have he := dist_le_pi_dist (edgeProfile ht w x y t) (vertexProfile ht w z) z
    rw [edgeProfile_side ht w h htt hz, vertexProfile, d_self ht w hw,
      Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg ht0 (d_nonneg ht w hw x z))] at he
    exact he

include hw in
theorem dist_edge_vertex {x y z : V} (h : G.Adj x y) {t : ℝ}
    (ht0 : 0 ≤ t) (htt : t ≤ w s(x,y)) :
    dist (edgeProfile ht w x y t) (vertexProfile ht w z) = edgeProfile ht w x y t z := by
  rcases side_cover ht h (z := z) with hz | hz
  · rw [dist_edge_vertex_of_side ht w hw h ht0 htt hz, edgeProfile_side ht w h htt hz]
  · rw [edgeProfile_side_other ht w h ht0 hz, ← edgeProfile_reverse ht w x y t]
    apply dist_edge_vertex_of_side ht w hw h.symm _ _ hz
    · linarith
    · rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; linarith


include hw in
/-- Two different edges oriented so that the intervening path joins y to a. -/
theorem dist_edges_ordered {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
    {s t : ℝ} (hs0 : 0 ≤ s) (hsL : s ≤ w s(x,y))
    (ht0 : 0 ≤ t) (htL : t ≤ w s(a,b))
    (ha : Side (G := G) y x a) (hx : Side (G := G) a b x) :
    dist (edgeProfile ht w x y s) (edgeProfile ht w a b t) =
      w s(x,y) - s + treeDist ht w y a + t := by
  apply le_antisymm
  · have hy := dist_same_edge ht w hw he hs0 hsL (hw _ he).le le_rfl
    rw [edgeProfile_length ht w hw he, abs_of_nonpos (by linarith : s - w s(x,y) ≤ 0)] at hy
    have hb := dist_same_edge ht w hw hf (le_refl (0 : ℝ)) (hw _ hf).le ht0 htL
    rw [edgeProfile_zero ht w hw hf, zero_sub, abs_neg, abs_of_nonneg ht0] at hb
    have h₁ := dist_triangle (edgeProfile ht w x y s) (vertexProfile ht w y)
      (edgeProfile ht w a b t)
    have h₂ := dist_triangle (vertexProfile ht w y) (vertexProfile ht w a)
      (edgeProfile ht w a b t)
    rw [hy] at h₁
    rw [dist_vertexProfile ht w hw, hb] at h₂
    linarith
  · have hv := dist_le_pi_dist (edgeProfile ht w x y s) (edgeProfile ht w a b t) x
    rw [edgeProfile_at_start ht w hw he hsL, edgeProfile_side ht w hf htL hx,
      treeDist_symm ht w x a, side_distance ht w he.symm ha,
      show s(y,x) = s(x,y) from Sym2.eq_swap, Real.dist_eq,
      abs_of_nonpos (by linarith [d_nonneg ht w hw y a])] at hv
    linarith

include hw in
theorem dist_distinct_edges_positive {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
    (hne : s(x,y) ≠ s(a,b))
    {s t : ℝ} (hs0 : 0 < s) (hsL : s < w s(x,y))
    (ht0 : 0 < t) (htL : t < w s(a,b)) :
    0 < dist (edgeProfile ht w x y s) (edgeProfile ht w a b t) := by
  have aux {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
      (hne : s(x,y) ≠ s(a,b)) {s t : ℝ}
      (hs0 : 0 < s) (hsL : s < w s(x,y)) (ht0 : 0 < t) (htL : t < w s(a,b))
      (ha : Side (G := G) y x a) :
      0 < dist (edgeProfile ht w x y s) (edgeProfile ht w a b t) := by
    rcases side_cover ht hf (z := x) with hx | hx
    · rw [dist_edges_ordered ht w hw he hf hs0.le hsL.le ht0.le htL.le ha hx]
      linarith [d_nonneg ht w hw y a]
    · have hb : Side (G := G) y x b :=
        (same_side_of_adj hf (by simpa only [show s(y,x) = s(x,y) from Sym2.eq_swap]
          using hne.symm)).mp ha
      rw [← edgeProfile_reverse ht w a b t,
        dist_edges_ordered ht w hw he hf.symm hs0.le hsL.le (sub_pos.mpr htL).le
          (by rw [show s(b,a) = s(a,b) from Sym2.eq_swap]; linarith) hb hx]
      linarith [d_nonneg ht w hw y b]
  rcases side_cover ht he (z := a) with ha | ha
  · rw [← edgeProfile_reverse ht w x y s]
    exact aux he.symm hf (by simpa only [show s(y,x) = s(x,y) from Sym2.eq_swap] using hne)
      (sub_pos.mpr hsL) (by rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; linarith) ht0 htL ha
  · exact aux he hf hne hs0 hsL ht0 htL ha

/-- Every vertex or edge point belongs to one of the closed intervals or is
an actual vertex. The subspace metric is inherited from the finite sup product. -/
def RealizationSet : Set (V → ℝ) :=
  {F | (∃ x, F = vertexProfile ht w x) ∨
    ∃ x y : V, G.Adj x y ∧ ∃ t ∈ Set.Icc 0 (w s(x,y)), F = edgeProfile ht w x y t}

abbrev Realization := ↥(RealizationSet ht w)

noncomputable def vertex (x : V) : Realization ht w :=
  ⟨vertexProfile ht w x, Or.inl ⟨x, rfl⟩⟩

noncomputable def edge {x y : V} (h : G.Adj x y) (t : Set.Icc 0 (w s(x,y))) :
    Realization ht w :=
  ⟨edgeProfile ht w x y t.val, Or.inr ⟨x,y,h,t.val,t.property,rfl⟩⟩

include hw in
theorem vertex_dist (x y : V) : dist (vertex ht w x) (vertex ht w y) = treeDist ht w x y :=
  dist_vertexProfile ht w hw x y

include hw in
theorem edge_dist {x y : V} (h : G.Adj x y) (s t : Set.Icc 0 (w s(x,y))) :
    dist (edge ht w h s) (edge ht w h t) = |s.val - t.val| :=
  dist_same_edge ht w hw h s.property.1 s.property.2 t.property.1 t.property.2

include hw in
theorem edge_isometry {x y : V} (h : G.Adj x y) : Isometry (edge ht w h) :=
  Isometry.of_dist_eq fun s t => edge_dist ht w hw h s t

omit [Fintype V] in
include hw in
theorem edge_zero_vertex {x y : V} (h : G.Adj x y) :
    edge ht w h ⟨0, le_rfl, (hw _ h).le⟩ = vertex ht w x :=
  Subtype.ext (edgeProfile_zero ht w hw h)

omit [Fintype V] in
include hw in
theorem edge_length_vertex {x y : V} (h : G.Adj x y) :
    edge ht w h ⟨w s(x,y), (hw _ h).le, le_rfl⟩ = vertex ht w y :=
  Subtype.ext (edgeProfile_length ht w hw h)

omit [Fintype V] in
include hw in
theorem edge_interior_ne_vertex {x y z : V} (_h : G.Adj x y)
    {t : ℝ} (h₀ : 0 < t) (hL : t < w s(x,y)) :
    edgeProfile ht w x y t ≠ vertexProfile ht w z := by
  intro he
  -- Directly use the distance-to-z formula, strictly positive on either side.
  have hp : 0 < edgeProfile ht w x y t z := by
    unfold edgeProfile
    exact lt_min (add_pos_of_pos_of_nonneg h₀ (d_nonneg ht w hw x z))
      (add_pos_of_pos_of_nonneg (sub_pos.mpr hL) (d_nonneg ht w hw y z))
  have hz : edgeProfile ht w x y t z = 0 := by
    rw [he, vertexProfile, d_self ht w hw]
  exact hp.ne' hz

include hw in
/-- Interior equality is exactly equality of an edge and its oriented
coordinate (with the reversal identification). -/
theorem edge_interior_eq_iff {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
    {s t : ℝ} (hs0 : 0 < s) (hsL : s < w s(x,y)) (ht0 : 0 < t) (htL : t < w s(a,b)) :
    edgeProfile ht w x y s = edgeProfile ht w a b t ↔
      (x = a ∧ y = b ∧ s = t) ∨ (x = b ∧ y = a ∧ s = w s(a,b) - t) := by
  constructor
  · intro heq
    have hE : s(x,y) = s(a,b) := by
      by_contra hn
      have hp := dist_distinct_edges_positive ht w hw he hf hn hs0 hsL ht0 htL
      rw [heq, _root_.dist_self] at hp
      exact (lt_irrefl _ hp)
    rcases Sym2.eq_iff.mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left
      refine ⟨rfl,rfl,?_⟩
      have hh := congrFun heq x
      rwa [edgeProfile_at_start ht w hw he hsL.le, edgeProfile_at_start ht w hw hf htL.le] at hh
    · right
      refine ⟨rfl,rfl,?_⟩
      have hh := congrFun heq x
      rwa [edgeProfile_at_start ht w hw he hsL.le, edgeProfile_at_end ht w hw hf ht0.le] at hh
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · exact edgeProfile_reverse ht w _ _ _

end Metric
end PinedaMetric
