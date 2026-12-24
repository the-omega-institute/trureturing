/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/IntrinsicMetric
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: IntrinsicMetric. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.SpinalRealization

set_option autoImplicit false
open Set SimpleGraph
open scoped Sym2
namespace PinedaMetric
open PinedaGeometry

variable {V : Type*} {G : SimpleGraph V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

theorem edge_reverse {x y : V} (h : G.Adj x y) (t : Set.Icc 0 (w s(x,y))) :
    edge ht w h.symm ⟨w s(x,y) - t.val, sub_nonneg.mpr t.property.2, by
      rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; linarith [t.property.1]⟩ =
    edge ht w h t :=
  Subtype.ext (edgeProfile_reverse ht w x y t.val)

/-- Travel inside actual closed graph edges, allowing a switch at a common glued point. -/
inductive EdgeChain : Realization ht w → Realization ht w → ℝ → Prop
  | refl (p : Realization ht w) : EdgeChain p p 0
  | single {x y : V} (h : G.Adj x y) (s t : Set.Icc 0 (w s(x,y))) :
      EdgeChain (edge ht w h s) (edge ht w h t) |s.val - t.val|
  | append {p q r : Realization ht w} {s t : ℝ} :
      EdgeChain p q s → EdgeChain q r t → EdgeChain p r (s+t)

theorem EdgeChain.reverse {p q : Realization ht w} {L : ℝ} (h : EdgeChain ht w p q L) :
    EdgeChain ht w q p L := by
  induction h with
  | refl p => exact .refl p
  | single h s t => rw [abs_sub_comm]; exact .single h t s
  | append _ _ hy hx => rw [add_comm]; exact .append hx hy

include hw in
theorem walk_chain {x y : V} (p : G.Walk x y) :
    EdgeChain ht w (vertex ht w x) (vertex ht w y) (walkLength w p) := by
  induction p with
  | nil => exact .refl _
  | @cons x u y h p ih =>
    have hL := (hw s(x,u) h).le
    have he := EdgeChain.single (ht := ht) (w := w) h ⟨0,le_rfl,hL⟩ ⟨w s(x,u),hL,le_rfl⟩
    rw [edge_zero_vertex ht w hw h, edge_length_vertex ht w hw h, zero_sub, abs_neg,
      abs_of_nonneg hL] at he
    rw [walkLength_cons]
    exact .append he ih

variable [Fintype V]

include hw in
theorem EdgeChain.dist_le {p q : Realization ht w} {L : ℝ} (h : EdgeChain ht w p q L) :
    dist p q ≤ L := by
  induction h with
  | refl p => rw [_root_.dist_self]
  | single h s t => rw [edge_dist ht w hw h s t]
  | append _ _ h₁ h₂ => exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

include hw in
theorem edge_chain_to_vertex {x y z : V} (h : G.Adj x y) (t : Set.Icc 0 (w s(x,y))) :
    EdgeChain ht w (edge ht w h t) (vertex ht w z) (dist (edge ht w h t) (vertex ht w z)) := by
  change EdgeChain ht w (edge ht w h t) (vertex ht w z)
    (dist (edgeProfile ht w x y t.val) (vertexProfile ht w z))
  rw [dist_edge_vertex ht w hw h t.property.1 t.property.2, edgeProfile]
  have hw' := (hw s(x,y) h).le
  have hx := EdgeChain.single (ht := ht) (w := w) h t ⟨0,le_rfl,hw'⟩
  have hy := EdgeChain.single (ht := ht) (w := w) h t ⟨w s(x,y),hw',le_rfl⟩
  rw [edge_zero_vertex ht w hw h, sub_zero, abs_of_nonneg t.property.1] at hx
  rw [edge_length_vertex ht w hw h, abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] at hy
  rcases le_total (t.val + treeDist ht w x z) (w s(x,y) - t.val + treeDist ht w y z) with hmin | hmin
  · rw [min_eq_left hmin]
    exact .append hx (walk_chain ht w hw (treeWalk ht x z))
  · rw [min_eq_right hmin]
    exact .append hy (walk_chain ht w hw (treeWalk ht y z))

include hw in
theorem edge_chain_ordered {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
    (s : Set.Icc 0 (w s(x,y))) (t : Set.Icc 0 (w s(a,b)))
    (ha : Side (G := G) y x a) (hx : Side (G := G) a b x) :
    EdgeChain ht w (edge ht w he s) (edge ht w hf t) (dist (edge ht w he s) (edge ht w hf t)) := by
  have hE := (hw s(x,y) he).le
  have hF := (hw s(a,b) hf).le
  have h₁ := EdgeChain.single (ht := ht) (w := w) he s ⟨w s(x,y),hE,le_rfl⟩
  have h₂ := EdgeChain.single (ht := ht) (w := w) hf ⟨0,le_rfl,hF⟩ t
  rw [edge_length_vertex ht w hw he, abs_of_nonpos (sub_nonpos.mpr s.property.2), neg_sub] at h₁
  rw [edge_zero_vertex ht w hw hf, zero_sub,abs_neg,abs_of_nonneg t.property.1] at h₂
  change EdgeChain ht w (edge ht w he s) (edge ht w hf t)
    (dist (edgeProfile ht w x y s.val) (edgeProfile ht w a b t.val))
  rw [dist_edges_ordered ht w hw he hf s.property.1 s.property.2 t.property.1 t.property.2 ha hx]
  exact .append (.append h₁ (walk_chain ht w hw (treeWalk ht y a))) h₂

include hw in
theorem edge_chain_between_edges {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
    (s : Set.Icc 0 (w s(x,y))) (t : Set.Icc 0 (w s(a,b))) :
    EdgeChain ht w (edge ht w he s) (edge ht w hf t) (dist (edge ht w he s) (edge ht w hf t)) := by
  by_cases hh : s(x,y) = s(a,b)
  · rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [edge_dist ht w hw he]
      exact .single he s t
    · rw [← edge_reverse ht w hf t, edge_dist ht w hw he]
      exact .single he s _
  have aux {x y a b : V} (he : G.Adj x y) (hf : G.Adj a b)
      (hh : s(a,b) ≠ s(y,x)) (s : Set.Icc 0 (w s(x,y))) (t : Set.Icc 0 (w s(a,b)))
      (hside : Side (G := G) y x a) :
      EdgeChain ht w (edge ht w he s) (edge ht w hf t) (dist (edge ht w he s) (edge ht w hf t)) := by
    rcases side_cover ht hf (z := x) with ha | hb
    · exact edge_chain_ordered ht w hw he hf s t hside ha
    · have hside' := (same_side_of_adj hf hh).mp hside
      rw [← edge_reverse ht w hf t]
      exact edge_chain_ordered ht w hw he hf.symm s _ hside' hb
  rcases side_cover ht he (z := a) with hxa | hya
  · rw [← edge_reverse ht w he s]
    exact aux he.symm hf (fun h => hh h.symm) _ t hxa
  · exact aux he hf (by rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; exact (fun h => hh h.symm)) s t hya

include hw in
/-- The sup distance is the actual gluing path distance. It is the least
length of an edge chain, and a chain attains it for every pair of points. -/
theorem edge_chain_distance (p q : Realization ht w) :
    IsLeast {L : ℝ | EdgeChain ht w p q L} (dist p q) := by
  refine ⟨?_, fun L hL => EdgeChain.dist_le ht w hw hL⟩
  have point_cases (p : Realization ht w) :
      (∃ x, p = vertex ht w x) ∨
      ∃ (x y : V) (h : G.Adj x y) (t : Set.Icc 0 (w s(x,y))), p = edge ht w h t := by
    rcases p.property with ⟨x,h⟩ | ⟨x,y,h,t,ht',he⟩
    · exact Or.inl ⟨x,Subtype.ext h⟩
    · exact Or.inr ⟨x,y,h,⟨t,ht'⟩,Subtype.ext he⟩
  change EdgeChain ht w p q (dist p q)
  rcases point_cases p with ⟨x,rfl⟩ | ⟨x,y,he,s,rfl⟩
  · rcases point_cases q with ⟨y,rfl⟩ | ⟨a,b,hf,t,rfl⟩
    · rw [vertex_dist ht w hw]
      exact walk_chain ht w hw (treeWalk ht x y)
    · rw [_root_.dist_comm]
      exact EdgeChain.reverse ht w (edge_chain_to_vertex ht w hw hf t)
  · rcases point_cases q with ⟨z,rfl⟩ | ⟨a,b,hf,t,rfl⟩
    · exact edge_chain_to_vertex ht w hw he s
    · exact edge_chain_between_edges ht w hw he hf s t

theorem realization_isCompact : IsCompact (RealizationSet ht w) := by
  classical
  let S : Set (V → ℝ) := Set.range (vertexProfile ht w) ∪
    ⋃ e : G.edgeSet, (edgeProfile ht w (ends e).1 (ends e).2) '' Icc 0 (w e.val)
  have hS : S = RealizationSet ht w := by
    ext F
    constructor
    · rintro (⟨v,rfl⟩ | h)
      · exact Or.inl ⟨v,rfl⟩
      · obtain ⟨e,t,hI,rfl⟩ := Set.mem_iUnion.mp h
        exact Or.inr ⟨_,_,ends_adj e,t,by simpa only [ends_eq] using hI,rfl⟩
    · rintro (⟨v,rfl⟩ | ⟨x,y,h,t,hI,rfl⟩)
      · exact Or.inl ⟨v,rfl⟩
      · let e : G.edgeSet := ⟨s(x,y),h⟩
        apply Or.inr
        apply Set.mem_iUnion.mpr
        use e
        rcases Sym2.eq_iff.mp (ends_eq e) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact ⟨t,hI,by rw [h₁,h₂]⟩
        · exact ⟨w s(x,y)-t,⟨sub_nonneg.mpr hI.2,by linarith [hI.1]⟩,
            by rw [h₁,h₂,edgeProfile_reverse]⟩
  rw [← hS]
  apply IsCompact.union (Set.finite_range _).isCompact
  apply isCompact_iUnion
  intro e
  apply isCompact_Icc.image
  apply continuous_pi
  intro v
  unfold edgeProfile
  fun_prop

end PinedaMetric
