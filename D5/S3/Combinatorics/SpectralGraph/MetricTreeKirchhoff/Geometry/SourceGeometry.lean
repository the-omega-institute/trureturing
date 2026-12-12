/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/SourceGeometry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: SourceGeometry. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.IntrinsicMetric

set_option autoImplicit false
open Set SimpleGraph
open scoped Sym2
namespace PinedaMetric
open PinedaGeometry

variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
include hw in
/-- A diametral isometric interval satisfying branching incidence gives the
required actual graph walk with the same endpoints and diameter. -/
theorem diametral_walk_from_interval {D : ℝ} (hD : 0 < D)
    (γ : Icc 0 D → Realization ht w) (hγ : Isometry γ)
    (hbound : ∀ P Q : Realization ht w, dist P Q ≤ D)
    (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ) :
    ∃ a b : V, γ ⟨0,le_rfl,hD.le⟩ = vertex ht w a ∧ γ ⟨D,hD.le,le_rfl⟩ = vertex ht w b ∧
      ∃ s : G.Walk a b, s.IsPath ∧ ¬s.Nil ∧ walkLength w s = D ∧
        (∀ x y, treeDist ht w x y ≤ walkLength w s) ∧
        (∀ v, 3 ≤ G.degree v → v ∈ s.support) ∧ G.degree a = 1 ∧ G.degree b = 1 := by
  let p : Icc 0 D := ⟨0,le_rfl,hD.le⟩
  let q : Icc 0 D := ⟨D,hD.le,le_rfl⟩
  have he : dist (γ p) (γ q) = D := by
    rw [hγ.dist_eq]
    change |0 - D| = D
    rw [zero_sub,abs_neg,abs_of_nonneg hD.le]
  apply diametral_walk_from_metric ht w hw hD hbound he
  intro v hv
  obtain ⟨x, hx⟩ := hbranch v hv
  rw [← hx,hγ.dist_eq,hγ.dist_eq]
  change |0-x.val| + |x.val-D| = D
  rw [zero_sub,abs_neg,abs_of_nonneg x.property.1,abs_of_nonpos (sub_nonpos.mpr x.property.2)]
  ring

/-- The coordinate distance of the glued spine and its pendant intervals. -/
noncomputable def spinalDistance {s : G.Walk a b} (ps : ∀ C : OffComponent s, ComponentPath s C) :
    SpinalPoint w ps → SpinalPoint w ps → ℝ
  | .inl x, .inl y => |x.val-y.val|
  | .inl x, .inr ⟨C,t⟩ => |x.val-walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)|+t.val
  | .inr ⟨C,t⟩, .inl x => |x.val-walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)|+t.val
  | .inr ⟨C,t⟩, .inr ⟨E,u⟩ =>
    @ite ℝ (C = E) (Classical.propDecidable _) |t.val-u.val|
      (t.val + |walkLength w (s.takeUntil (ps E).root (ps E).leaves.1) -
        walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)| + u.val)

omit [DecidableRel G.Adj] in
theorem spinalPoint_dist {s : G.Walk a b} (hs : s.IsPath)
    (ps : ∀ C : OffComponent s, ComponentPath s C) (P Q : SpinalPoint w ps) :
    dist (spinalPointEquiv ht w hw hs ps P) (spinalPointEquiv ht w hw hs ps Q) =
      spinalDistance w ps P Q := by
  classical
  change dist (spinalPointToRealization ht w hw ps P) (spinalPointToRealization ht w hw ps Q) =
    spinalDistance w ps P Q
  rcases P with c | ⟨C,t⟩ <;> rcases Q with d | ⟨E,u⟩
  · exact dist_at_same_path ht w hw hs (pathPoint_at ht w hw s c) (pathPoint_at ht w hw s d)
  · exact at_dist_spine_pendant ht w hw hs (ps E).isPath (ps E).leaves
      (pathPoint_at ht w hw s c)
      (pathPoint_at ht w hw (ps E).walk ⟨u.val,u.property.1.le,u.property.2⟩)
  · rw [_root_.dist_comm]
    exact at_dist_spine_pendant ht w hw hs (ps C).isPath (ps C).leaves
      (pathPoint_at ht w hw s d)
      (pathPoint_at ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩)
  · by_cases hCE : C = E
    · subst E
      simp only [spinalDistance]
      exact dist_at_same_path ht w hw (ps C).isPath
        (pathPoint_at ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩)
        (pathPoint_at ht w hw (ps C).walk ⟨u.val,u.property.1.le,u.property.2⟩)
    · simp only [spinalDistance,ite_eq_right hCE]
      exact at_dist_distinct_pendants ht w hw hs (ps C).isPath (ps E).isPath
        (ps C).leaves (ps E).leaves (component_paths_tail_disjoint (ps C) (ps E) hCE)
        (pathPoint_at ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩)
        (pathPoint_at ht w hw (ps E).walk ⟨u.val,u.property.1.le,u.property.2⟩)

omit [Fintype V] [DecidableRel G.Adj] in
include hw in
theorem pendant_fits_diameter {s : G.Walk a b} (hs : s.IsPath)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    {C : OffComponent s} (p : ComponentPath s C) :
    let x := walkLength w (s.takeUntil p.root p.leaves.1)
    let l := walkLength w p.walk
    let D := walkLength w s
    0 < x ∧ x < D ∧ 0 < l ∧ l ≤ min x (D-x) := by
  obtain ⟨_,_,hb⟩ := pendant_distance_bound ht w hs hd p.isPath p.leaves
  have hpos := walkLength_pos w hw p.walk p.nonempty
  have hl := hb.trans (min_le_left _ _)
  have hr := hb.trans (min_le_right _ _)
  exact ⟨by linarith,by linarith,hpos,hb⟩

omit [DecidableRel G.Adj] in
theorem spine_betweenness {s : G.Walk a b} (hs : s.IsPath)
    (ps : ∀ C : OffComponent s, ComponentPath s C) (P : Realization ht w) :
    dist (vertex ht w a) P + dist P (vertex ht w b) = walkLength w s ↔
      P ∈ range (pathPoint ht w hw s) := by
  let e := spinalPointEquiv ht w hw hs ps
  let A : SpinalPoint w ps := Sum.inl ⟨0, le_rfl, walkLength_nonneg w hw s⟩
  let B : SpinalPoint w ps := Sum.inl ⟨walkLength w s, walkLength_nonneg w hw s, le_rfl⟩
  have hA : e A = vertex ht w a := pathPoint_zero ht w hw hs
  have hB : e B = vertex ht w b := pathPoint_end ht w hw hs
  constructor
  · intro h
    obtain ⟨Q,rfl⟩ := e.surjective P
    rcases Q with c | ⟨C,t⟩
    · exact ⟨c,rfl⟩
    · rw [← hA, ← hB] at h
      let Q : SpinalPoint w ps := Sum.inr ⟨C,t⟩
      change dist (e A) (e Q) + dist (e Q) (e B) = walkLength w s at h
      have ha := spinalPoint_dist ht w hw hs ps A Q
      have hb := spinalPoint_dist ht w hw hs ps Q B
      change dist (e A) (e Q) = _ at ha
      change dist (e Q) (e B) = _ at hb
      rw [ha,hb] at h
      let x := walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)
      have hx := at_bounds ht w hw (vertex_at_of_mem ht w hs (ps C).leaves.1)
      change 0 ≤ x ∧ x ≤ walkLength w s at hx
      change |0-x| + t.val + (|walkLength w s-x| + t.val) = walkLength w s at h
      rw [zero_sub,abs_neg,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
      linarith [t.property.1]
  · rintro ⟨c,rfl⟩
    rw [← pathPoint_zero ht w hw hs, ← pathPoint_end ht w hw hs,
      (pathPoint_isometry ht w hw hs).dist_eq, (pathPoint_isometry ht w hw hs).dist_eq]
    change |0-c.val| + |c.val-walkLength w s| = walkLength w s
    rw [zero_sub,abs_neg,abs_of_nonneg c.property.1,abs_of_nonpos (sub_nonpos.mpr c.property.2)]
    ring

end PinedaMetric
