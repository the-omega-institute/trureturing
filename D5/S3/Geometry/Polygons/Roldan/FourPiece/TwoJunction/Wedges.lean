/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Wedges
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Intact wedges of the normalized two-junction network. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Exterior
import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Normalization

/-! Intact wedges of the normalized two-junction network. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound
open Set

private theorem horizontal_coords {a b k : ℤ} (hk : 0 ≤ k)
    {z : Plane} (hz : z ∈ segment ℝ (Vertex.point (a,b)) (Vertex.point (a+k,b))) :
    (a : ℝ) ≤ z.1 ∧ z.2 = b := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  simp [Vertex.point,latticePoint,smul_eq_mul]
  constructor
  · nlinarith [mul_nonneg ht hk',congrArg (fun u : ℝ => u*(a : ℝ)) hst]
  · linear_combination congrArg (fun u : ℝ => u*(b : ℝ)) hst

private theorem left_wedge_clear {n a b k : ℤ} (hk : 0 < k)
    {T : Finset (Fin 6)} (hT : (3 : Fin 6) ∉ T) :
    Disjoint (yWedge n (a,b) 1).strict (twoJunctionTrace (a,b) (a+k,b) {2,4} T) := by
  apply Set.disjoint_left.mpr
  intro z hz ht
  have hx : z.1 < (a : ℝ) := hz.2.1
  have hs : z.1+z.2 < (↑(a+b) : ℝ) := hz.2.2.2.2.2
  push_cast at hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases ht with (ht | ⟨r,hr,t,ht,rfl⟩) | ⟨r,hr,t,ht,rfl⟩
  · exact (not_lt_of_ge (horizontal_coords hk.le ht).1) hx
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hs
      linarith
    · norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hx
  · fin_cases r
    all_goals first | exact hT hr |
      (norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hx hs; linarith)

private theorem upper_wedge_clear {n a b k : ℤ} (hk : 0 ≤ k)
    {T : Finset (Fin 6)} (hT : ∀ r ∈ T, r = 0 ∨ r = 4 ∨ r = 5) :
    Disjoint (yWedge n (a,b) 0).strict (twoJunctionTrace (a,b) (a+k,b) {2,4} T) := by
  apply Set.disjoint_left.mpr
  intro z hz ht
  have hy : (b : ℝ) < z.2 := hz.2.2.1
  have hs : (↑(a+b) : ℝ) < z.1+z.2 := hz.2.2.2.2.1
  push_cast at hs
  rcases ht with (ht | ⟨r,hr,t,ht,rfl⟩) | ⟨r,hr,t,ht,rfl⟩
  · have h := (horizontal_coords hk ht).2
    linarith
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;>
      norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hy hs <;> linarith
  · rcases hT r hr with rfl | rfl | rfl <;>
      norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hy <;> linarith

private theorem lower_wedge_clear {n a b k : ℤ} (hk : 0 ≤ k)
    {T : Finset (Fin 6)} (hT : ∀ r ∈ T, r = 0 ∨ r = 1 ∨ r = 2) :
    Disjoint (yWedge n (a,b) 2).strict (twoJunctionTrace (a,b) (a+k,b) {2,4} T) := by
  apply Set.disjoint_left.mpr
  intro z hz ht
  have hx : (a : ℝ) < z.1 := hz.1
  have hy : z.2 < (b : ℝ) := hz.2.2.2.1
  rcases ht with (ht | ⟨r,hr,t,ht,rfl⟩) | ⟨r,hr,t,ht,rfl⟩
  · have h := (horizontal_coords hk ht).2
    linarith
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hy
      linarith
    · norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hx
  · rcases hT r hr with rfl | rfl | rfl <;>
      norm_num [ray,Vertex.point,latticePoint,smul_eq_mul] at hy <;> linarith

private theorem left_wedge_piece {n a b k : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) (hk : 0 < k) (hv : InteriorApex n a b)
    (h₂ : (2 : Fin 6) ∈ transitionRays p (a,b))
    (h₄ : (4 : Fin 6) ∈ transitionRays p (a,b))
    {T : Finset (Fin 6)} (hT : (3 : Fin 6) ∉ T)
    (hN : InterfaceNetwork p ⊆ twoJunctionTrace (a,b) (a+k,b) {2,4} T) :
    ∃ i, piece p i = (secondWedge n a (a+b)).region :=
  hp.yWedge_eq_piece hn hv 1 h₂ h₄ ((left_wedge_clear hk hT).mono_right hN)

private theorem left_wedge_apex {n a b : ℤ} (hv : InteriorApex n a b) :
    (Vertex.point (a,b)) ∈ (secondWedge n a (a+b)).region :=
  (yWedge_ray_subsets (v := (a,b)) hv 1).1 (left_mem_segment _ _ _)

theorem EastwardJunctions.two_y_regions {n a b k : ℤ} {p : Pieces4}
    (h : EastwardJunctions n p a b k) (hp : Partitions n p) (hn : 0 < n)
    (hr : transitionRays p (a+k,b) = {1,3,5}) : TwoYRegions n p := by
  have h₂ : (2 : Fin 6) ∈ transitionRays p (a,b) := by rw [h.left_rays]; decide
  have h₄ : (4 : Fin 6) ∈ transitionRays p (a,b) := by rw [h.left_rays]; decide
  have hn3 : (3 : Fin 6) ∉ (transitionRays p (a+k,b)).erase 3 := Finset.notMem_erase _ _
  obtain ⟨i,hi⟩ := left_wedge_piece hp hn h.length_pos h.apex_left h₂ h₄ hn3 h.covers
  have hright := h.covers
  have he : ({1,3,5} : Finset (Fin 6)).erase 3 = {1,5} := by decide
  rw [hr,he] at hright
  let q := mapped .negate p
  have htr := symmetry_trace_subset .negate hright
  have e₁ : ({2,4} : Finset (Fin 6)).image (symmetryDirection .negate) = {1,5} := by decide
  have e₂ : ({1,5} : Finset (Fin 6)).image (symmetryDirection .negate) = {2,4} := by decide
  rw [e₁,e₂] at htr
  have hp₁ : symmetryVertex .negate ((a,b) : Vertex) = (-a-k+k,-b) := by
    simp [symmetryVertex]
  have hp₂ : symmetryVertex .negate ((a+k,b) : Vertex) = (-a-k,-b) := by
    simp [symmetryVertex]; omega
  rw [hp₁,hp₂] at htr
  have hN : InterfaceNetwork q ⊆ twoJunctionTrace (-a-k,-b) (-a-k+k,-b) {2,4} {1,5} := by
    intro z hz
    rcases htr hz with (hs | hs) | hs
    · apply Or.inl ∘ Or.inl
      rw [segment_symm]
      exact hs
    · exact Or.inr hs
    · exact Or.inl (Or.inr hs)
  have hs := symmetryVertex_apex .negate (v := (a+k,b)) h.apex_right
  rw [hp₂] at hs
  have h₂' : (2 : Fin 6) ∈ transitionRays q (-a-k,-b) := by
    rw [← hp₂, ← show symmetryDirection .negate 5 = 2 by decide, mapped_transition_mem_iff hp]
    rw [hr]; decide
  have h₄' : (4 : Fin 6) ∈ transitionRays q (-a-k,-b) := by
    rw [← hp₂, ← show symmetryDirection .negate 1 = 4 by decide, mapped_transition_mem_iff hp]
    rw [hr]; decide
  obtain ⟨j,hj⟩ := left_wedge_piece (hp.mapped .negate) hn h.length_pos hs h₂' h₄'
    (by decide) hN
  have hne : i ≠ j := by
    intro hij
    have hv := hi.symm ▸ left_wedge_apex h.apex_left
    have hv' := (mapped_piece_mem_iff .negate p i (Vertex.point (a,b))).mpr hv
    rw [hij,hj] at hv'
    have hle : -(a : ℝ) ≤ (↑(-a-k) : ℝ) := hv'.1.2
    push_cast at hle
    have hk : (0 : ℝ) < k := by exact_mod_cast h.length_pos
    linarith
  exact ⟨i,j,a,b,k,hne,by have := h.length_pos; omega,h.apex_left,h.apex_right,hi,hj⟩

/-- The exact ambient regions of two intact class-A wedges at a common apex. -/
def TwoIntactYWedges (n : ℤ) (p : Pieces4) (v : Vertex) : Prop :=
  ∃ (i j : Fin 4) (r s : Fin 3), i ≠ j ∧ r ≠ s ∧
    piece p i = (yWedge n v r).region ∧ piece p j = (yWedge n v s).region

theorem EastwardJunctions.yt_intact_wedges {n a b k : ℤ} {p : Pieces4}
    (h : EastwardJunctions n p a b k) (hp : Partitions n p) (hn : 0 < n)
    {r : Fin 6} (h₀ : r ≠ 0) (h₃ : r ≠ 3)
    (hr : transitionRays p (a+k,b) = {0,3,r}) : TwoIntactYWedges n p (a,b) := by
  have hv₀ : (0 : Fin 6) ∈ transitionRays p (a,b) := by rw [h.left_rays]; decide
  have hv₂ : (2 : Fin 6) ∈ transitionRays p (a,b) := by rw [h.left_rays]; decide
  have hv₄ : (4 : Fin 6) ∈ transitionRays p (a,b) := by rw [h.left_rays]; decide
  have hn3 : (3 : Fin 6) ∉ (transitionRays p (a+k,b)).erase 3 := Finset.notMem_erase _ _
  obtain ⟨i,hi⟩ := left_wedge_piece hp hn h.length_pos h.apex_left hv₂ hv₄ hn3 h.covers
  have hN := h.covers
  rw [hr] at hN
  have ht : ∀ d ∈ ({0,3,r} : Finset (Fin 6)).erase 3, d = 0 ∨ d = r := by
    intro d hd
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl h
    · exact (hn h).elim
    · exact Or.inr h
  have hr' : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 := by
    fin_cases r <;> first | contradiction | decide
  obtain ⟨z,hz⟩ := yWedge_strict_nonempty (v := (a,b)) h.apex_left 1
  have hzi : z ∈ piece p i :=
    hi.symm ▸ interior_subset (Bounds.strict_eq_interior_region _ ▸ hz)
  have hr'' : (r = 1 ∨ r = 2) ∨ (r = 4 ∨ r = 5) := by tauto
  rcases hr'' with hUp | hDown
  · have htrace : ∀ d ∈ ({0,3,r} : Finset (Fin 6)).erase 3, d = 0 ∨ d = 1 ∨ d = 2 := by
      intro d hd
      rcases ht d hd with h | rfl
      · exact Or.inl h
      · exact Or.inr hUp
    obtain ⟨j,hj⟩ := hp.yWedge_eq_piece hn h.apex_left 2 hv₄ hv₀
      ((lower_wedge_clear h.length_pos.le htrace).mono_right hN)
    refine ⟨i,j,1,2,?_,by decide,hi,hj⟩
    intro he
    have hzj : z ∈ (yWedge n (a,b) 2).region := hj ▸ (he ▸ hzi)
    exact (not_lt_of_ge (show (a : ℝ) ≤ z.1 from hzj.1.1))
      (show z.1 < (a : ℝ) from hz.2.1)
  · have htrace : ∀ d ∈ ({0,3,r} : Finset (Fin 6)).erase 3, d = 0 ∨ d = 4 ∨ d = 5 := by
      intro d hd
      rcases ht d hd with h | rfl
      · exact Or.inl h
      · exact Or.inr hDown
    obtain ⟨j,hj⟩ := hp.yWedge_eq_piece hn h.apex_left 0 hv₀ hv₂
      ((upper_wedge_clear h.length_pos.le htrace).mono_right hN)
    refine ⟨i,j,1,0,?_,by decide,hi,hj⟩
    intro he
    have hzj : z ∈ (yWedge n (a,b) 0).region := hj ▸ (he ▸ hzi)
    exact (not_lt_of_ge (show (↑(a+b) : ℝ) ≤ z.1+z.2 from hzj.2.2.1))
      (show z.1+z.2 < (↑(a+b) : ℝ) from hz.2.2.2.2.2)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
