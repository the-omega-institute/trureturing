/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Regions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The two-Y and Y-and-T regions of an actual partition. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Wedges

/-! The two-Y and Y-and-T regions of an actual partition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound
open Set

private def turnY : List Symmetry := [.swap,.mirror]

private def reflectY : List Symmetry := [.swap,.negate]

private def reflectWedge (j : Fin 3) : Fin 3 := ![1,0,2] j

private theorem reflectWedge_injective : Function.Injective reflectWedge := by
  have h : Function.Involutive reflectWedge := by intro j; fin_cases j <;> decide
  exact h.injective

private theorem turnY_piece {n : ℤ} {p : Pieces4} {v : Vertex} {i : Fin 4} {j : Fin 3}
    (h : piece p i = (yWedge n v j).region) :
    piece (oriented p turnY) i = (yWedge n (orientedVertex turnY v) (j+1)).region := by
  change piece (mapped .mirror (mapped .swap p)) i =
    (yWedge n (-v.2-v.1,v.1) (j+1)).region
  rw [mapped_piece,mapped_piece,h,Set.image_image]
  apply image_eq_of_mem (Symmetry.swap.plane.trans Symmetry.mirror.plane)
  intro z
  change (-z.2-z.1,z.1) ∈ (yWedge n (-v.2-v.1,v.1) (j+1)).region ↔ _
  fin_cases j
  all_goals
    simp [yWedge,firstWedge,secondWedge,thirdWedge,hex,Bounds.region,between,Fin.reduceAdd]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem reflectY_piece {n : ℤ} {p : Pieces4} {v : Vertex} {i : Fin 4} {j : Fin 3}
    (h : piece p i = (yWedge n v j).region) :
    piece (oriented p reflectY) i =
      (yWedge n (orientedVertex reflectY v) (reflectWedge j)).region := by
  change piece (mapped .negate (mapped .swap p)) i =
    (yWedge n (-v.2,-v.1) (reflectWedge j)).region
  rw [mapped_piece,mapped_piece,h,Set.image_image]
  apply image_eq_of_mem (Symmetry.swap.plane.trans Symmetry.negate.plane)
  intro z
  change (-z.2,-z.1) ∈ (yWedge n (-v.2,-v.1) (reflectWedge j)).region ↔ _
  fin_cases j
  all_goals
    simp [yWedge,reflectWedge,firstWedge,secondWedge,thirdWedge,hex,Bounds.region,between]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem TwoIntactYWedges.turn {n : ℤ} {p : Pieces4} {v : Vertex}
    (h : TwoIntactYWedges n p v) :
    TwoIntactYWedges n (oriented p turnY) (orientedVertex turnY v) := by
  obtain ⟨i,j,r,s,hij,hrs,hi,hj⟩ := h
  exact ⟨i,j,r+1,s+1,hij,fun h => hrs (add_right_cancel h),turnY_piece hi,turnY_piece hj⟩

private theorem TwoIntactYWedges.reflect {n : ℤ} {p : Pieces4} {v : Vertex}
    (h : TwoIntactYWedges n p v) :
    TwoIntactYWedges n (oriented p reflectY) (orientedVertex reflectY v) := by
  obtain ⟨i,j,r,s,hij,hrs,hi,hj⟩ := h
  exact ⟨i,j,reflectWedge r,reflectWedge s,hij,fun h => hrs (reflectWedge_injective h),
    reflectY_piece hi,reflectY_piece hj⟩

private theorem TwoIntactYWedges.in_sector {n : ℤ} {p : Pieces4} {v : Vertex}
    (h : TwoIntactYWedges n p v) (hv : InteriorApex n v.1 v.2)
    (ha : 0 ≤ v.1) (hb : 0 ≤ v.2) : YTRegions n p := by
  obtain ⟨i,j,r,s,hij,hrs,hi,hj⟩ := h
  have hs := hv.2.2.2.2.2
  fin_cases r <;> fin_cases s <;> try contradiction
  · exact ⟨i,j,v.1,v.2,hij,ha,hb,hs,Or.inr (Or.inr ⟨hi,hj⟩)⟩
  · exact ⟨i,j,v.1,v.2,hij,ha,hb,hs,Or.inl ⟨hi,hj⟩⟩
  · exact ⟨j,i,v.1,v.2,hij.symm,ha,hb,hs,Or.inr (Or.inr ⟨hj,hi⟩)⟩
  · exact ⟨i,j,v.1,v.2,hij,ha,hb,hs,Or.inr (Or.inl ⟨hi,hj⟩)⟩
  · exact ⟨j,i,v.1,v.2,hij.symm,ha,hb,hs,Or.inl ⟨hj,hi⟩⟩
  · exact ⟨j,i,v.1,v.2,hij.symm,ha,hb,hs,Or.inr (Or.inl ⟨hj,hi⟩)⟩

private def hasNonnegativePair (v : Vertex) : Prop :=
  (0 ≤ v.1 ∧ 0 ≤ v.2) ∨ (0 ≤ -v.2-v.1 ∧ 0 ≤ v.1) ∨ (0 ≤ v.2 ∧ 0 ≤ -v.2-v.1)

private theorem turnY₂_coords (v : Vertex) :
    orientedVertex turnY (orientedVertex turnY v) = (v.2,-v.2-v.1) := by
  change (-v.1-(-v.2-v.1),-v.2-v.1) = _
  congr 1
  omega

private theorem TwoIntactYWedges.turn_into_sector {n : ℤ} {p : Pieces4} {v : Vertex}
    (h : TwoIntactYWedges n p v) (hv : InteriorApex n v.1 v.2)
    (hs : hasNonnegativePair v) : ∃ g : List Symmetry, YTRegions n (oriented p g) := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨[],h.in_sector hv ha hb⟩
  · exact ⟨turnY,h.turn.in_sector (orientedVertex_apex turnY hv) ha hb⟩
  · have hv' := orientedVertex_apex turnY (orientedVertex_apex turnY hv)
    refine ⟨turnY ++ turnY,?_⟩
    rw [oriented_append]
    apply h.turn.turn.in_sector hv'
    · rwa [turnY₂_coords]
    · rwa [turnY₂_coords]

/-- The class-A rotation and reflection move the apex into the sector
prescribed by the existing YTRegions predicate and permute whole wedges. -/
theorem TwoIntactYWedges.normalize_yt {n : ℤ} {p : Pieces4} {v : Vertex}
    (h : TwoIntactYWedges n p v) (hv : InteriorApex n v.1 v.2) :
    ∃ g : List Symmetry, YTRegions n (oriented p g) := by
  have hs : hasNonnegativePair v ∨ hasNonnegativePair (orientedVertex reflectY v) := by
    change hasNonnegativePair v ∨ hasNonnegativePair (-v.2,-v.1)
    unfold hasNonnegativePair
    dsimp only
    omega
  rcases hs with hs | hs
  · exact h.turn_into_sector hv hs
  · obtain ⟨g,hg⟩ := h.reflect.turn_into_sector (orientedVertex_apex reflectY hv) hs
    exact ⟨reflectY ++ g,by rw [oriented_append]; exact hg⟩

/-- The two-junction, one-inner-edge geometry for arbitrary actual four-piece
partitions with no full chord. -/
theorem Partitions.two_junction_region_geometry {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) (hc : ¬ HasFullChord n p)
    (h3 : (junctionVertices n p 3).card = 2)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 1) :
    ∃ g : List Symmetry, TwoYRegions n (oriented p g) ∨ YTRegions n (oriented p g) := by
  obtain ⟨g,a,b,k,h⟩ := hp.two_junctions_normalize hn hc h3 h4 he
  have hq := oriented_partitions hp g
  rcases h.right_rays with ht | ⟨r,h₀,h₃,ht⟩
  · exact ⟨g,Or.inl (h.two_y_regions hq hn ht)⟩
  · obtain ⟨g',hg'⟩ := (h.yt_intact_wedges hq hn h₀ h₃ ht).normalize_yt h.apex_left
    exact ⟨g ++ g',Or.inr (by rw [oriented_append]; exact hg')⟩

/-- The verified geometry feeds the prior arithmetic and congruence analysis,
excluding defect one in this graph case. -/
theorem no_defect_one_two_junctions {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) (hnc : Noncongruent p)
    (hc : ¬ HasFullChord n p)
    (h3 : (junctionVertices n p 3).card = 2)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 1) :
    defect p ≠ 1 := by
  obtain ⟨g,h | h⟩ := hp.two_junction_region_geometry hn hc h3 h4 he
  · rw [← oriented_defect p g]
    exact no_defect_one_two_y_regions (by omega) (oriented_noncongruent hnc g) h
  · rw [← oriented_defect p g]
    exact no_defect_one_yt_regions (by omega) (oriented_noncongruent hnc g) h

end D5.S3.Geometry.Polygons.Roldan.FourPiece
