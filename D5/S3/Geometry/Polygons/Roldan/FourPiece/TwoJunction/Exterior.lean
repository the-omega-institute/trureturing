/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Exterior
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Identification of intact exterior wedges from the interface rays. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Incidence

/-! Identification of intact exterior wedges from the interface rays. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound
open Set

/-- A convex lattice region inside the hexagon whose strict part misses the
network is contained in one actual piece. -/
theorem Partitions.region_subset_piece_of_clear {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) {b : Bounds}
    (hb : b.region ⊆ (hex n).region) (hne : b.strict.Nonempty)
    (hdis : Disjoint b.strict (InterfaceNetwork p)) :
    ∃ i : Fin 4, b.region ⊆ piece p i := by
  classical
  obtain ⟨x,hx⟩ := hne
  rw [Bounds.strict_eq_interior_region] at hx hdis
  have hcov : ∀ z ∈ b.region, ∃ i, z ∈ piece p i := by
    intro z hz
    exact Set.mem_iUnion.mp (hp.realization_cover hn ▸ hb hz)
  obtain ⟨i,hi⟩ := hcov x (interior_subset hx)
  let T := ⋃ j : {j : Fin 4 // j ≠ i}, piece p j.val
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun j => closed_real (p j.val))
  have hS : IsClosed (piece p i) := closed_real (p i)
  have hxT : x ∉ T := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp hdis hx ⟨j.val,i,j.property,hj,hi⟩
  have hU : interior b.region ⊆ piece p i := by
    intro y hy
    by_contra hyi
    have hu : interior b.region ⊆ Tᶜ ∪ (piece p i)ᶜ := by
      intro z hz
      by_cases hzT : z ∈ T
      · right
        intro hzi
        obtain ⟨j,hj⟩ := mem_iUnion.mp hzT
        exact Set.disjoint_left.mp hdis hz ⟨j.val,i,j.property,hj,hzi⟩
      · exact Or.inl hzT
    obtain ⟨z,hz,hzT,hzi⟩ :=
      b.convex.interior.isPreconnected _ _ hT.isOpen_compl hS.isOpen_compl hu
        ⟨x,hx,hxT⟩ ⟨y,hy,hyi⟩
    obtain ⟨j,hj⟩ := hcov z (interior_subset hz)
    by_cases hji : j = i
    · exact hzi (hji ▸ hj)
    · exact hzT (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  exact ⟨i,fun z hz => close_openSegment hS
    ((b.convex.openSegment_interior_self_subset_interior hx hz).trans hU)⟩

private theorem axes_eq_of_raySegment {a b : Axis} {k l : ℤ} {v : Vertex} {d : Fin 6}
    (ha : raySegment v d ⊆ a.line k) (hb : raySegment v d ⊆ b.line l) : a = b := by
  have h₁ := line_gradient_iff a k v (v + ray d)
    (ha (left_mem_segment _ _ _)) (ha (right_mem_segment _ _ _))
  have h₂ := line_gradient_iff b l v (v + ray d)
    (hb (left_mem_segment _ _ _)) (hb (right_mem_segment _ _ _))
  cases a <;> cases b <;> try rfl
  all_goals fin_cases d <;> simp [ray] at h₁ h₂

/-- Whenever a piece contains a unit interface ray, the supporting line
keeps the entire piece on the side of any strict witness in that piece. -/
theorem Partitions.piece_side_of_transition {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} {d : Fin 6} {i : Fin 4}
    {a : Axis} {k : ℤ} {b : Bool} {x : Plane}
    (hd : d ∈ transitionRays p v) (hR : raySegment v d ⊆ piece p i)
    (hL : raySegment v d ⊆ a.line k) (hx : x ∈ piece p i)
    (hxs : x ∈ strictSide a k b) : piece p i ⊆ side a k b := by
  obtain ⟨j,l,hjl,hjlR⟩ := (hp.transition_iff_segment_interface v d).mp hd
  have hpartner : ∃ j, i ≠ j ∧ raySegment v d ⊆ piece p i ∩ piece p j := by
    by_cases hij : i = j
    · exact ⟨l,hij.trans_ne hjl,fun _ h => ⟨hR h,(hjlR h).2⟩⟩
    · exact ⟨j,hij,fun _ h => ⟨hR h,(hjlR h).1⟩⟩
  obtain ⟨j,hij,hI⟩ := hpartner
  have hv := hI (left_mem_segment ℝ v.point (v + ray d).point)
  have hw := hI (right_mem_segment ℝ v.point (v + ray d).point)
  rcases hp.flat_interfaces hij with hempty | ⟨y,_,hsingle⟩ | ⟨a',k',y,z,_,_,_,hy,hz,he,hsep⟩
  · rw [hempty] at hv
    exact (Set.notMem_empty _ hv).elim
  · rw [hsingle,mem_singleton_iff] at hv hw
    exact (point_add_ray_ne v d (hw.trans hv.symm)).elim
  · have hL' : raySegment v d ⊆ a'.line k' := by
      apply Subset.trans hI
      rw [he]
      exact segment_subset_line hy hz
    have haa := axes_eq_of_raySegment hL' hL
    subst a'
    have hkk : k' = k := by
      have h : (k' : ℝ) = k := (hL' (left_mem_segment _ _ _)).symm.trans
        (hL (left_mem_segment _ _ _))
      exact_mod_cast h
    subst k'
    cases b
    · rcases hsep with h | h
      · exact h.1
      · exact (not_lt_of_ge (show (k : ℝ) ≤ a.coord x from h.1 hx)
          (show a.coord x < (k : ℝ) from hxs)).elim
    · rcases hsep with h | h
      · exact (not_lt_of_ge (show a.coord x ≤ (k : ℝ) from h.1 hx)
          (show (k : ℝ) < a.coord x from hxs)).elim
      · exact h.1

def yWedge (n : ℤ) (v : Vertex) (j : Fin 3) : Bounds :=
  ![firstWedge n v.2 (v.1+v.2), secondWedge n v.1 (v.1+v.2), thirdWedge n v.1 v.2] j

def yWedgeRay₁ (j : Fin 3) : Fin 6 := ![0,2,4] j

def yWedgeRay₂ (j : Fin 3) : Fin 6 := ![2,4,0] j

private def yWedgeAxis₁ (j : Fin 3) : Axis := ![.y,.sum,.x] j

private def yWedgeAxis₂ (j : Fin 3) : Axis := ![.sum,.x,.y] j

private def yWedgeLevel₁ (v : Vertex) (j : Fin 3) : ℤ := ![v.2,v.1+v.2,v.1] j

private def yWedgeLevel₂ (v : Vertex) (j : Fin 3) : ℤ := ![v.1+v.2,v.1,v.2] j

private def yWedgeUpper₁ (j : Fin 3) : Bool := ![true,false,true] j

private def yWedgeUpper₂ (j : Fin 3) : Bool := ![true,false,false] j

private theorem yWedge_region {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2)
    (j : Fin 3) :
    (yWedge n v j).region = (hex n).region ∩
      side (yWedgeAxis₁ j) (yWedgeLevel₁ v j) (yWedgeUpper₁ j) ∩
      side (yWedgeAxis₂ j) (yWedgeLevel₂ v j) (yWedgeUpper₂ j) := by
  obtain ⟨hx,hx',hy,hy',hs,hs'⟩ := hv
  have hxr : -(n : ℝ) < v.1 := by exact_mod_cast hx
  have hxr' : (v.1 : ℝ) < n := by exact_mod_cast hx'
  have hyr : -(n : ℝ) < v.2 := by exact_mod_cast hy
  have hyr' : (v.2 : ℝ) < n := by exact_mod_cast hy'
  have hsr : -(n : ℝ) < (v.1 : ℝ) + v.2 := by exact_mod_cast hs
  have hsr' : (v.1 : ℝ) + v.2 < n := by exact_mod_cast hs'
  fin_cases j <;> ext z <;>
    simp [yWedge, firstWedge, secondWedge, thirdWedge, hex, Bounds.region, between,
      yWedgeAxis₁, yWedgeAxis₂, yWedgeLevel₁, yWedgeLevel₂, yWedgeUpper₁, yWedgeUpper₂,
      side, Axis.lower, Axis.upper, Axis.coord]
  all_goals constructor <;> intro h
  all_goals
    simp only [and_assoc] at h ⊢
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    try obtain ⟨h₆,h₇,h₈⟩ := h₆
    repeat' first | constructor | linarith

private theorem apex_margin {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2) :
    -(n : ℝ) + 1 ≤ v.1 ∧ (v.1 : ℝ) + 1 ≤ n ∧
    -(n : ℝ) + 1 ≤ v.2 ∧ (v.2 : ℝ) + 1 ≤ n ∧
    -(n : ℝ) + 1 ≤ (v.1 : ℝ) + v.2 ∧ (v.1 : ℝ) + v.2 + 1 ≤ n := by
  obtain ⟨hx,hx',hy,hy',hs,hs'⟩ := hv
  exact ⟨by exact_mod_cast (show -n+1 ≤ v.1 by omega),
    by exact_mod_cast (show v.1+1 ≤ n by omega),
    by exact_mod_cast (show -n+1 ≤ v.2 by omega),
    by exact_mod_cast (show v.2+1 ≤ n by omega),
    by exact_mod_cast (show -n+1 ≤ v.1+v.2 by omega),
    by exact_mod_cast (show v.1+v.2+1 ≤ n by omega)⟩

theorem yWedge_strict_nonempty {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2)
    (j : Fin 3) : (yWedge n v j).strict.Nonempty := by
  obtain ⟨hx,hx',hy,hy',hs,hs'⟩ := apex_margin hv
  obtain ⟨hx0,hx1,hy0,hy1,hs0,hs1⟩ := hv
  fin_cases j
  · refine ⟨((v.1 : ℝ), (v.2 : ℝ)+1/4),?_⟩
    simp [yWedge,firstWedge,hex,Bounds.strict]
    repeat' first | constructor | linarith
  · refine ⟨((v.1 : ℝ)-1/4, (v.2 : ℝ)),?_⟩
    simp [yWedge,secondWedge,hex,Bounds.strict]
    repeat' first | constructor | linarith
  · refine ⟨((v.1 : ℝ)+1/4, (v.2 : ℝ)-1/4),?_⟩
    simp [yWedge,thirdWedge,hex,Bounds.strict]
    repeat' first | constructor | linarith

theorem yWedge_ray_subsets {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2)
    (j : Fin 3) :
    raySegment v (yWedgeRay₁ j) ⊆ (yWedge n v j).region ∧
    raySegment v (yWedgeRay₂ j) ⊆ (yWedge n v j).region := by
  obtain ⟨hx,hx',hy,hy',hs,hs'⟩ := apex_margin hv
  obtain ⟨hx0,hx1,hy0,hy1,hs0,hs1⟩ := hv
  constructor <;> apply (yWedge n v j).convex.segment_subset
  all_goals fin_cases j <;>
    simp [yWedge,yWedgeRay₁,yWedgeRay₂,ray,firstWedge,secondWedge,thirdWedge,
      hex,Bounds.region,between,Vertex.point,latticePoint] <;>
    repeat' first | constructor | linarith

private theorem yWedge_ray_lines (v : Vertex) (j : Fin 3) :
    raySegment v (yWedgeRay₁ j) ⊆ (yWedgeAxis₁ j).line (yWedgeLevel₁ v j) ∧
    raySegment v (yWedgeRay₂ j) ⊆ (yWedgeAxis₂ j).line (yWedgeLevel₂ v j) := by
  constructor <;> apply segment_subset_line <;> fin_cases j <;>
    simp [yWedgeRay₁,yWedgeRay₂,yWedgeAxis₁,yWedgeAxis₂,yWedgeLevel₁,yWedgeLevel₂,
      ray,Axis.line,Axis.coord,Vertex.point,latticePoint] <;> ring

/-- The two bounding transitions and the absence of a network edge in an
open Y wedge identify the closed wedge with a whole partition piece. -/
theorem Partitions.yWedge_eq_piece {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) {v : Vertex} (hv : InteriorApex n v.1 v.2)
    (j : Fin 3) (h₁ : yWedgeRay₁ j ∈ transitionRays p v)
    (h₂ : yWedgeRay₂ j ∈ transitionRays p v)
    (hclear : Disjoint (yWedge n v j).strict (InterfaceNetwork p)) :
    ∃ i, piece p i = (yWedge n v j).region := by
  have he := yWedge_region hv j
  have hne := yWedge_strict_nonempty hv j
  obtain ⟨i,hi⟩ := hp.region_subset_piece_of_clear hn (by rw [he]; exact fun _ h => h.1.1)
    hne hclear
  obtain ⟨x,hx⟩ := hne
  rw [Bounds.strict_eq_interior_region] at hx
  have hs₁ := interior_of_side (b := yWedgeUpper₁ j)
    (show (yWedge n v j).region ⊆ side (yWedgeAxis₁ j) (yWedgeLevel₁ v j) (yWedgeUpper₁ j)
      by rw [he]; exact fun _ h => h.1.2) hx
  have hs₂ := interior_of_side (b := yWedgeUpper₂ j)
    (show (yWedge n v j).region ⊆ side (yWedgeAxis₂ j) (yWedgeLevel₂ v j) (yWedgeUpper₂ j)
      by rw [he]; exact fun _ h => h.2) hx
  have hL := yWedge_ray_lines v j
  have hR := yWedge_ray_subsets hv j
  have hi₁ := hp.piece_side_of_transition h₁ (hR.1.trans hi) hL.1
    (hi (interior_subset hx)) hs₁
  have hi₂ := hp.piece_side_of_transition h₂ (hR.2.trans hi) hL.2
    (hi (interior_subset hx)) hs₂
  refine ⟨i,Subset.antisymm ?_ hi⟩
  rw [he]
  exact fun _ hz => ⟨⟨hp.piece_subset_hex hn i hz,hi₁ hz⟩,hi₂ hz⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
