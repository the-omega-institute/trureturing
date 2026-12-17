/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Normalization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Orientation of a two-junction network along a horizontal axis. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Symmetry

/-! Orientation of a two-junction network along a horizontal axis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound

/-- Coordinates for the extracted two-junction network after aligning its
interior segment eastward from a Y junction. -/
structure EastwardJunctions (n : ℤ) (p : Pieces4) (a b k : ℤ) : Prop where
  length_pos : 0 < k
  apex_left : InteriorApex n a b
  apex_right : InteriorApex n (a+k) b
  left_rays : transitionRays p (a,b) = {0,2,4}
  right_rays : transitionRays p (a+k,b) = {1,3,5} ∨
    ∃ r : Fin 6, r ≠ 0 ∧ r ≠ 3 ∧ transitionRays p (a+k,b) = {0,3,r}
  covers : InterfaceNetwork p ⊆ twoJunctionTrace (a,b) (a+k,b)
    {2,4} ((transitionRays p (a+k,b)).erase 3)

private theorem FlatEdge.ray_mem_transition {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} {v : Vertex} {d : Fin 6}
    (hd : raySegment v d ⊆ (hp.flatEdge e.property).support) :
    d ∈ transitionRays p v :=
  (hp.transition_iff_segment_interface v d).mpr
    ⟨e.val.1,e.val.2,ne_of_lt (mem_flatEdgePairs.mp e.property).1,
      (hp.flatEdge e.property).interface_eq.symm ▸ hd⟩

private theorem card_three_through :
    ∀ S : Finset (Fin 6), S.card = 3 → (0 : Fin 6) ∈ S → (3 : Fin 6) ∈ S →
      ∃ r : Fin 6, r ≠ 0 ∧ r ≠ 3 ∧ S = {0,3,r} := by
  intro S hcard h₀ h₃
  obtain ⟨r,hr,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0,3} : Finset (Fin 6))) (t := S) (by rw [hcard]; decide)
  have hne : r ≠ 0 ∧ r ≠ 3 := by simpa using hn
  refine ⟨r,hne.1,hne.2,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · have h03 : (0 : Fin 6) ≠ 3 := by decide
    rw [hcard]
    simp [h03,hne.1.symm,hne.2.symm]

private theorem y_rays_of_zero {S : Finset (Fin 6)} (h : YRays S) (h₀ : (0 : Fin 6) ∈ S) :
    S = {0,2,4} := by
  rcases h with h | h
  · exact h
  · rw [h] at h₀
    exact (by decide : (0 : Fin 6) ∉ ({1,3,5} : Finset (Fin 6))) h₀ |>.elim

private theorem y_rays_of_three {S : Finset (Fin 6)} (h : YRays S) (h₃ : (3 : Fin 6) ∈ S) :
    S = {1,3,5} := by
  rcases h with h | h
  · rw [h] at h₃
    exact (by decide : (3 : Fin 6) ∉ ({0,2,4} : Finset (Fin 6))) h₃ |>.elim
  · exact h

private theorem normalize_from_y {n : ℤ} {p : Pieces4} {hp : Partitions n p}
    {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e) (hn : 0 < n)
    {v w : Vertex} (hv : (hp.flatEdge e.property).endpoint v)
    (hw : (hp.flatEdge e.property).endpoint w) (hne : v ≠ w)
    {d : Fin 6} (hd : raySegment v d ⊆ (hp.flatEdge e.property).support)
    (hy : YRays (transitionRays p v))
    (ht : YRays (transitionRays p w) ∨ d ∈ transitionRays p w) :
    ∃ (g : List Symmetry) (a b k : ℤ), EastwardJunctions n (oriented p g) a b k := by
  let E := hp.flatEdge e.property
  let g := alignDirection d
  let q := oriented p g
  let v' := orientedVertex g v
  have hg : orientedDirection g d = 0 := alignedDirection d
  have hg' : orientedDirection g (d+3) = 3 := by rw [orientedDirection_opposite,hg]; decide
  have vertex_junction {u : Vertex} (hu : E.endpoint u) : u ∈ junctionVertices n p 3 := by
    rcases hu with rfl | rfl
    · exact h.first_junction
    · exact h.last_junction
  obtain ⟨_,hsv,_⟩ := junction_three_node (vertex_junction hv)
  obtain ⟨_,hsw,hcw⟩ := junction_three_node (vertex_junction hw)
  have hv' := orientedVertex_apex g ((strict_iff_apex n v).mp hsv)
  have hw' := orientedVertex_apex g ((strict_iff_apex n w).mp hsw)
  have hdv : d ∈ transitionRays p v := FlatEdge.ray_mem_transition (hp := hp) (e := e) hd
  have hdw : d+3 ∈ transitionRays p w :=
    FlatEdge.ray_mem_transition (hp := hp) (e := e) (E.reverse_ray hv hw hne.symm hd)
  obtain ⟨k,hk,hkw⟩ := E.other_end_along_ray hv hw hne.symm hd
  have hew : orientedVertex g w = (v'.1+k,v'.2) := by
    rw [hkw,orientedVertex_add_ray,hg]
    apply Prod.ext <;> simp [v',ray]
  have hv'pair : orientedVertex g v = (v'.1,v'.2) := rfl
  have hLv := oriented_transitionRays hp g v
  have hLw := oriented_transitionRays hp g w
  rw [hv'pair] at hLv
  rw [hew] at hLw hw'
  have h₀ : (0 : Fin 6) ∈ transitionRays q (v'.1,v'.2) := by
    rw [hLv,← hg]
    exact Finset.mem_image.mpr ⟨d,hdv,rfl⟩
  have h₃ : (3 : Fin 6) ∈ transitionRays q (v'.1+k,v'.2) := by
    rw [hLw,← hg']
    exact Finset.mem_image.mpr ⟨d+3,hdw,rfl⟩
  have hl : transitionRays q (v'.1,v'.2) = {0,2,4} := by
    apply y_rays_of_zero _ h₀
    rw [hLv]
    exact oriented_yRays g hy
  have hr : transitionRays q (v'.1+k,v'.2) = {1,3,5} ∨
      ∃ r : Fin 6, r ≠ 0 ∧ r ≠ 3 ∧ transitionRays q (v'.1+k,v'.2) = {0,3,r} := by
    rcases ht with hY | hT
    · left
      apply y_rays_of_three _ h₃
      rw [hLw]
      exact oriented_yRays g hY
    · right
      have hc : (transitionRays q (v'.1+k,v'.2)).card = 3 := by
        rw [hLw,Finset.card_image_of_injective _ (orientedDirection_injective g),
          (hp.interior_transition_count hsw (by omega)).trans hcw]
      apply card_three_through _ hc _ h₃
      rw [hLw,← hg]
      exact Finset.mem_image.mpr ⟨d,hT,rfl⟩
  refine ⟨g,v'.1,v'.2,k,hk,hv',hw',hl,hr,?_⟩
  have htrace := oriented_trace_subset g (h.network_subset_trace hn hv hw hne hd)
  rw [image_erase_direction,image_erase_direction,hg,hg',← hLv,← hLw,
    hv'pair,hew,hl] at htrace
  have he : ({0,2,4} : Finset (Fin 6)).erase 0 = {2,4} := by decide
  rw [he] at htrace
  exact htrace

/-- Proposition 7.1's two-junction incidence, transported by a list of
actual hexagon symmetries so that the left junction is a Y. -/
theorem Partitions.two_junctions_normalize {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) (hc : ¬ HasFullChord n p)
    (h3 : (junctionVertices n p 3).card = 2)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 1) :
    ∃ (g : List Symmetry) (a b k : ℤ), EastwardJunctions n (oriented p g) a b k := by
  obtain ⟨e,h⟩ := hp.two_junction_incidence hn hc h3 h4 he
  let E := hp.flatEdge e.property
  have hv : E.endpoint E.first := Or.inl rfl
  have hw : E.endpoint E.last := Or.inr rfl
  obtain ⟨d,hd,_⟩ := E.endpoint_direction hv
  have hd' := E.reverse_ray hv hw E.distinct.symm hd
  have he : ∀ d : Fin 6, d+3+3 = d := by decide
  have hy' := h.y_or_through hn hc hw hd'
  rw [he] at hy'
  rcases h.y_or_through hn hc hv hd with hy | ht
  · exact normalize_from_y h hn hv hw E.distinct hd hy hy'
  · rcases hy' with hy | ht'
    · exact normalize_from_y h hn hw hv E.distinct.symm hd' hy (Or.inr ht)
    · exact (h.no_double_extension hn hc hv hw E.distinct hd ⟨ht,ht'⟩).elim

end D5.S3.Geometry.Polygons.Roldan.FourPiece
