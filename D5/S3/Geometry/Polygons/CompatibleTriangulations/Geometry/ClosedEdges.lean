/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/ClosedEdges
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Closed edges for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.EdgeCrossing

namespace CompatibleTriangulations

open Set

private theorem ctDet_eq_zero_of_mem_segment {a b x : CTPoint}
    (hx : x ∈ segment ℝ a b) : ctDet a b x = 0 := by
  obtain ⟨u, v, _, _, huv, rfl⟩ := hx
  have hu : u = 1 - v := by linarith
  subst u
  change ctDet a b (ReflexivityWalk.betweenPoint a b v) = 0
  exact ReflexivityWalk.turn_between_self a b v

theorem segment_crossing_iff_openSegment_crossing {I : Type}
    {p : I → CTPoint} (hp : ctGeneral p)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty ↔
      (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    refine ⟨x, mem_openSegment_of_ne_left_right ?_ ?_ hx₁,
      mem_openSegment_of_ne_left_right ?_ ?_ hx₂⟩
    · rintro rfl
      exact hp.2 c d a hcd had.symm hac (ctDet_eq_zero_of_mem_segment hx₂)
    · rintro rfl
      exact hp.2 c d b hcd hbd.symm hbc (ctDet_eq_zero_of_mem_segment hx₂)
    · rintro rfl
      exact hp.2 a b c hab hbc hac.symm (ctDet_eq_zero_of_mem_segment hx₁)
    · rintro rfl
      exact hp.2 a b d hab hbd had.symm (ctDet_eq_zero_of_mem_segment hx₁)
  · rintro ⟨x, hx₁, hx₂⟩
    exact ⟨x, openSegment_subset_segment ℝ _ _ hx₁,
      openSegment_subset_segment ℝ _ _ hx₂⟩

theorem segment_crossing_of_sameOrderType {I : Type}
    {p q : I → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hs : ctSameOrderType p q)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty ↔
      (segment ℝ (q a) (q b) ∩ segment ℝ (q c) (q d)).Nonempty := by
  rw [segment_crossing_iff_openSegment_crossing hp hab hac had hbc hbd hcd,
    segment_crossing_iff_openSegment_crossing hq hab hac had hbc hbd hcd]
  exact openSegment_crossing_of_sameOrderType hp hq hs hab hac had hbc hcd

theorem segments_intersect_in_shared_vertex (a b c : CTPoint) (h : ctDet a b c ≠ 0) :
    segment ℝ a b ∩ segment ℝ a c = {a} := by
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨u,v,_,_,huv,rfl⟩ := hx₂
    have hu : u = 1 - v := by linarith
    subst u
    have hz : ctDet a b (ReflexivityWalk.betweenPoint a c v) = 0 :=
      ctDet_eq_zero_of_mem_segment hx₁
    have he : ctDet a b (ReflexivityWalk.betweenPoint a c v) = v * ctDet a b c := by
      change ReflexivityWalk.turn66 a b (ReflexivityWalk.betweenPoint a c v) = _
      rw [ReflexivityWalk.turn_between]
      change (1-v) * ctDet a b a + v * ctDet a b c = _
      have haa : ctDet a b a = 0 := by simp [ctDet]
      rw [haa, mul_zero, zero_add]
    rw [he] at hz
    have hv : v = 0 := (mul_eq_zero.mp hz).resolve_right h
    simp [hv]
  · rintro rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

end CompatibleTriangulations
