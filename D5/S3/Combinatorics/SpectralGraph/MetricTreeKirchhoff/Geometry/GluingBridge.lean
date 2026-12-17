/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/GluingBridge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: GluingBridge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.MetricBridge

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
namespace PinedaMetric

open PinedaGeometry
variable {V : Type*} {G : SimpleGraph V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

noncomputable def ends (e : G.edgeSet) : V × V :=
  (Sym2.mk_surjective e.val).choose

theorem ends_eq (e : G.edgeSet) : s((ends e).1,(ends e).2) = e.val :=
  (Sym2.mk_surjective e.val).choose_spec

theorem ends_adj (e : G.edgeSet) : G.Adj (ends e).1 (ends e).2 := by
  change s((ends e).1,(ends e).2) ∈ G.edgeSet
  rw [ends_eq]
  exact e.property

/-- One point for each actual graph vertex and one open interval for each
actual unoriented edge. An arbitrary orientation is chosen for each edge. -/
def NormalPoint := V ⊕ (Σ e : G.edgeSet, Set.Ioo 0 (w e.val))

noncomputable def NormalPoint.toRealization : NormalPoint (G := G) w → Realization ht w
  | .inl v => vertex ht w v
  | .inr ⟨e,t⟩ =>
    edge ht w (ends_adj e) ⟨t.val, t.property.1.le, by rw [ends_eq]; exact t.property.2.le⟩

include hw in
theorem normal_injective [Fintype V] : Function.Injective (NormalPoint.toRealization ht w) := by
  intro p q h
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      have hd := congrArg (fun z : Realization ht w => (z : V → ℝ) x) h
      change treeDist ht w x x = treeDist ht w y x at hd
      rw [d_self ht w hw] at hd
      exact congrArg Sum.inl ((treeDist_eq_zero_iff ht w hw).mp hd.symm).symm
    | inr q =>
      obtain ⟨e,t⟩ := q
      have hi : t.val < w s((ends e).1,(ends e).2) := by rw [ends_eq]; exact t.property.2
      exact (edge_interior_ne_vertex ht w hw (ends_adj e) t.property.1 hi
        (congrArg Subtype.val h.symm)).elim
  | inr p =>
    cases q with
    | inl y =>
      obtain ⟨e,t⟩ := p
      have hi : t.val < w s((ends e).1,(ends e).2) := by rw [ends_eq]; exact t.property.2
      exact (edge_interior_ne_vertex ht w hw (ends_adj e) t.property.1 hi
        (congrArg Subtype.val h)).elim
    | inr q =>
      obtain ⟨e,s⟩ := p
      obtain ⟨f,t⟩ := q
      have hs : s.val < w s((ends e).1,(ends e).2) := by rw [ends_eq]; exact s.property.2
      have ht' : t.val < w s((ends f).1,(ends f).2) := by rw [ends_eq]; exact t.property.2
      have heq := (edge_interior_eq_iff ht w hw (ends_adj e) (ends_adj f)
        s.property.1 hs t.property.1 ht').mp (congrArg Subtype.val h)
      have hE : e = f := by
        apply Subtype.ext
        rw [← ends_eq e, ← ends_eq f]
        exact Sym2.eq_iff.mpr (heq.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))
      subst f
      have hT : s.val = t.val := by
        rcases heq with heq | heq
        · exact heq.2.2
        · exact ((ends_adj e).ne heq.1).elim
      have hst : s = t := Subtype.ext hT
      subst t
      rfl

include hw in
theorem normal_surjective : Function.Surjective (NormalPoint.toRealization ht w) := by
  intro p
  rcases p.property with ⟨x,hx⟩ | ⟨x,y,h,t,ht',hp⟩
  · exact ⟨.inl x,Subtype.ext hx.symm⟩
  · by_cases h0 : t = 0
    · exact ⟨.inl x, Subtype.ext (by rw [hp,h0,edgeProfile_zero ht w hw h]; rfl)⟩
    by_cases hL : t = w s(x,y)
    · exact ⟨.inl y, Subtype.ext (by rw [hp,hL,edgeProfile_length ht w hw h]; rfl)⟩
    let e : G.edgeSet := ⟨s(x,y), h⟩
    have he := Sym2.eq_iff.mp (ends_eq e)
    have hpos : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm h0)
    have hlt : t < w s(x,y) := lt_of_le_of_ne ht'.2 hL
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · refine ⟨.inr ⟨e, ⟨t,hpos,hlt⟩⟩, Subtype.ext ?_⟩
      change edgeProfile ht w (ends e).1 (ends e).2 t = p.val
      rw [h₁,h₂,hp]
    · refine ⟨.inr ⟨e, ⟨w s(x,y) - t,sub_pos.mpr hlt,by linarith⟩⟩, Subtype.ext ?_⟩
      change edgeProfile ht w (ends e).1 (ends e).2 (w s(x,y) - t) = p.val
      rw [h₁,h₂,hp,edgeProfile_reverse]

/-- The normalized gluing point set is in bijection with the metric realization. -/
noncomputable def normalEquiv [Fintype V] : NormalPoint (G := G) w ≃ Realization ht w :=
  Equiv.ofBijective (NormalPoint.toRealization ht w)
    ⟨normal_injective ht w hw,normal_surjective ht w hw⟩

section Metric
variable [Fintype V]

omit [Fintype V] in
include hw in
/-- The metric point is affine in the two endpoint distance vectors.
The cut lemmas make the choice of the nearer endpoint consistent at every vertex. -/
theorem edgeProfile_affine {x y z : V} (h : G.Adj x y) {t : ℝ}
    (h0 : 0 ≤ t) (hL : t ≤ w s(x,y)) :
    edgeProfile ht w x y t z =
      (1-t/w s(x,y))*vertexProfile ht w x z + (t/w s(x,y))*vertexProfile ht w y z := by
  rcases side_cover ht h (z := z) with hs | hs
  · rw [edgeProfile_side ht w h hL hs, vertexProfile, vertexProfile, side_distance ht w h hs]
    field_simp [(hw s(x,y) h).ne']
    ring
  · rw [edgeProfile_side_other ht w h h0 hs, vertexProfile, vertexProfile,
      side_distance ht w h.symm hs, show s(y,x) = s(x,y) from Sym2.eq_swap]
    field_simp [(hw s(x,y) h).ne']
    ring

include hw in
theorem dist_edge_le_of_endpoints {x y : V} (h : G.Adj x y) {t D : ℝ} (F : V → ℝ)
    (h0 : 0 ≤ t) (hL : t ≤ w s(x,y))
    (hD : 0 ≤ D) (hx : dist (vertexProfile ht w x) F ≤ D)
    (hy : dist (vertexProfile ht w y) F ≤ D) :
    dist (edgeProfile ht w x y t) F ≤ D := by
  apply (dist_pi_le_iff hD).mpr
  intro z
  have hx' := (dist_le_pi_dist _ _ z).trans hx
  have hy' := (dist_le_pi_dist _ _ z).trans hy
  rw [Real.dist_eq] at hx' hy' ⊢
  rw [edgeProfile_affine ht w hw h h0 hL]
  have hθ : 0 ≤ t/w s(x,y) := div_nonneg h0 (hw s(x,y) h).le
  have hθ' : t/w s(x,y) ≤ 1 := (div_le_one (hw s(x,y) h)).mpr hL
  rw [show (1-t/w s(x,y))*vertexProfile ht w x z +
      t/w s(x,y)*vertexProfile ht w y z - F z =
      (1-t/w s(x,y))*(vertexProfile ht w x z-F z) +
      (t/w s(x,y))*(vertexProfile ht w y z-F z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ'),abs_of_nonneg hθ]
  calc
    _ ≤ (1-t/w s(x,y))*D+(t/w s(x,y))*D :=
      add_le_add (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hθ'))
        (mul_le_mul_of_nonneg_left hy' hθ)
    _ = D := by ring

include hw in
theorem realization_diameter_bound (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ x y, treeDist ht w x y ≤ D) (p q : Realization ht w) :
    dist p q ≤ D := by
  have aux (x : V) (q : Realization ht w) : dist (vertexProfile ht w x) q.val ≤ D := by
    rcases q.property with ⟨y,hy⟩ | ⟨a,b,he,t,ht',hq⟩
    · rw [hy,dist_vertexProfile ht w hw]
      exact hdiam x y
    · rw [hq,_root_.dist_comm]
      apply dist_edge_le_of_endpoints ht w hw he _ ht'.1 ht'.2 hD
      · rw [dist_vertexProfile ht w hw]; exact hdiam a x
      · rw [dist_vertexProfile ht w hw]; exact hdiam b x
  change dist p.val q.val ≤ D
  rcases p.property with ⟨x,hx⟩ | ⟨x,y,he,t,ht',hp⟩
  · rw [hx]; exact aux x q
  · rw [hp]
    exact dist_edge_le_of_endpoints ht w hw he _ ht'.1 ht'.2 hD (aux x q) (aux y q)

include hw in
/-- A strict interior point cannot be diametral because every vertex
distance vector changes with slope of magnitude one along its edge. -/
theorem dist_interior_lt_diameter {x y : V} (h : G.Adj x y) {t D : ℝ}
    (h0 : 0 < t) (hL : t < w s(x,y)) (F : V → ℝ)
    (hx : dist (vertexProfile ht w x) F ≤ D)
    (hy : dist (vertexProfile ht w y) F ≤ D) :
    dist (edgeProfile ht w x y t) F < D := by
  have hn : 0 ≤ D := dist_nonneg.trans hx
  have hDp : 0 < D := by
    have hxy := dist_triangle (vertexProfile ht w x) F (vertexProfile ht w y)
    rw [dist_vertexProfile ht w hw,d_adj ht w h,_root_.dist_comm F] at hxy
    linarith [hw s(x,y) h]
  apply (dist_pi_lt_iff hDp).mpr
  intro z
  have hx' := (dist_le_pi_dist _ _ z).trans hx
  have hy' := (dist_le_pi_dist _ _ z).trans hy
  rw [Real.dist_eq,abs_le] at hx' hy'
  rw [Real.dist_eq,abs_lt]
  unfold vertexProfile at hx' hy'
  rcases side_cover ht h (z := z) with hs | hs
  · rw [edgeProfile_side ht w h hL.le hs]
    rw [side_distance ht w h hs] at hy'
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [edgeProfile_side_other ht w h h0.le hs]
    rw [side_distance ht w h.symm hs,show s(y,x) = s(x,y) from Sym2.eq_swap] at hx'
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]

include hw in
theorem diametral_realization_vertices {D : ℝ} {p q : Realization ht w}
    (hbound : ∀ x y : Realization ht w, dist x y ≤ D) (heq : dist p q = D) :
    ∃ x y : V, p = vertex ht w x ∧ q = vertex ht w y := by
  have aux (p q : Realization ht w) (he : dist p q = D) : ∃ x, p = vertex ht w x := by
    rcases p.property with ⟨x,hx⟩ | ⟨x,y,h,t,ht',hp⟩
    · exact ⟨x,Subtype.ext hx⟩
    · by_cases h0 : t = 0
      · exact ⟨x,Subtype.ext (by rw [hp,h0,edgeProfile_zero ht w hw h];rfl)⟩
      by_cases hL : t = w s(x,y)
      · exact ⟨y,Subtype.ext (by rw [hp,hL,edgeProfile_length ht w hw h];rfl)⟩
      have hlt := dist_interior_lt_diameter ht w hw h (lt_of_le_of_ne ht'.1 (Ne.symm h0))
        (lt_of_le_of_ne ht'.2 hL) q.val (hbound (vertex ht w x) q) (hbound (vertex ht w y) q)
      change dist p.val q.val = D at he
      rw [hp] at he
      exact (hlt.ne he).elim
  obtain ⟨x,hx⟩ := aux p q heq
  obtain ⟨y,hy⟩ := aux q p (by rw [_root_.dist_comm,heq])
  exact ⟨x,y,hx,hy⟩

include hw in
theorem diameter_attained_at_vertices [Nonempty V] :
    ∃ x y : V, ∀ p q : Realization ht w, dist p q ≤ dist (vertex ht w x) (vertex ht w y) := by
  classical
  obtain ⟨xy,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun xy => treeDist ht w xy.1 xy.2) Finset.univ_nonempty
  refine ⟨xy.1,xy.2,fun p q => ?_⟩
  rw [vertex_dist ht w hw]
  exact realization_diameter_bound ht w hw _ (d_nonneg ht w hw _ _)
    (fun x y => hmax (x,y) (Finset.mem_univ _)) p q

include hw in
/-- A vertex on the metric geodesic between the endpoints of an actual
simple graph path must occur in its support. -/
theorem vertex_on_geodesic_iff_mem_support {a b z : V} {p : G.Walk a b} (hp : p.IsPath) :
    dist (vertex ht w a) (vertex ht w z) + dist (vertex ht w z) (vertex ht w b) =
      dist (vertex ht w a) (vertex ht w b) ↔ z ∈ p.support := by
  classical
  simp only [vertex_dist ht w hw,treeDist_eq ht w hp]
  constructor
  · intro he
    obtain ⟨r,q,hq,hleave⟩ := exists_pendant_prefix ht p z
    have ha := path_append_of_leavesSpine (hp.takeUntil hleave.1) hq
      (p.support_takeUntil_subset_support hleave.1) hleave
    have hb := path_append_of_leavesSpine (hp.dropUntil hleave.1).reverse hq
      (fun _ hz => p.support_dropUntil_subset_support hleave.1
        (by simpa [Walk.support_reverse] using hz)) hleave
    have hsum := congrArg (walkLength w) (p.take_spec hleave.1)
    rw [walkLength_append] at hsum
    rw [treeDist_eq ht w ha,treeDist_symm ht w b z,treeDist_eq ht w hb,
      walkLength_append,walkLength_append,walkLength_reverse] at he
    have hzero : walkLength w q = 0 := by linarith
    have hnil : q.Nil := by
      by_contra hn
      exact (walkLength_pos w hw q hn).ne' hzero
    exact hnil.eq ▸ hleave.1
  · intro hz
    have hsum := congrArg (walkLength w) (p.take_spec hz)
    rw [walkLength_append] at hsum
    rw [treeDist_eq ht w (hp.takeUntil hz),treeDist_eq ht w (hp.dropUntil hz)]
    exact hsum

include hw in
/-- A metric diameter pair and the metric branching-incidence hypothesis give
the graph walk and hypotheses required by the checked decomposition. -/
theorem diametral_walk_from_metric [DecidableRel G.Adj] {D : ℝ} {p q : Realization ht w}
    (hpos : 0 < D) (hbound : ∀ x y : Realization ht w, dist x y ≤ D)
    (heq : dist p q = D)
    (hbranch : ∀ z, 3 ≤ G.degree z → dist p (vertex ht w z) + dist (vertex ht w z) q = D) :
    ∃ a b : V, p = vertex ht w a ∧ q = vertex ht w b ∧
      ∃ s : G.Walk a b, s.IsPath ∧ ¬s.Nil ∧ walkLength w s = D ∧
        (∀ x y, treeDist ht w x y ≤ walkLength w s) ∧
        (∀ z, 3 ≤ G.degree z → z ∈ s.support) ∧ G.degree a = 1 ∧ G.degree b = 1 := by
  obtain ⟨a,b,ha,hb⟩ := diametral_realization_vertices ht w hw hbound heq
  subst p
  subst q
  let s := treeWalk ht a b
  have hs := treeWalk_isPath ht a b
  have hlen : walkLength w s = D := (vertex_dist ht w hw a b).symm.trans heq
  have hn : ¬s.Nil := by
    intro hn
    have hz : treeDist ht w a b = 0 := (treeDist_eq_zero_iff ht w hw).mpr hn.eq
    exact hpos.ne' (hlen.symm.trans hz)
  have hd (x y : V) : treeDist ht w x y ≤ walkLength w s := by
    rw [hlen,← vertex_dist ht w hw]
    exact hbound _ _
  have hdeg := diameter_endpoint_degree ht w hw hs hn hd
  refine ⟨a,b,rfl,rfl,s,hs,hn,hlen,hd,?_,hdeg⟩
  intro z hz
  apply (vertex_on_geodesic_iff_mem_support ht w hw hs).mp
  rw [heq]
  exact hbranch z hz

end Metric
end PinedaMetric
