/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/ThreeBoundsY
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Three-piece lattice-box partitions with an interior Y-junction. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.ThreeBounds
import D5.S3.Geometry.Polygons.Roldan.InteriorTriple

/-! Three-piece lattice-box partitions with an interior Y-junction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeBounds

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification
open D5.S3.Geometry.Polygons.Roldan.TripleIncidence
open Set

open private vertex_mem_cell midpoint_mem_cells cell_incident midpoint_nonlattice
  axis_level_of_ray center_has_side distinct_side perm_of_triple axisOf level
  from D5.S3.Geometry.Polygons.Roldan.InteriorTriple

private theorem ray_support {B : Bounds} {x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : Partitions B p) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t))
    {j : Fin 6} (hj : f j ≠ f (previous j)) :
    let a := rayAxis j
    Interfaces.piece p (f j) ⊆ side (axisOf a) (level x y a) (triangleSide j a) ∧
      Interfaces.piece p (f (previous j)) ⊆ side (axisOf a) (level x y a) (triangleSide (previous j) a) := by
  have common {z : Plane}
      (h : z ∈ (incidentCell x y j).region ∩ (incidentCell x y (previous j)).region) :
      z ∈ Interfaces.piece p (f j) ∩ Interfaces.piece p (f (previous j)) :=
    ⟨mem_real.mpr ⟨_,hc j,h.1⟩, mem_real.mpr ⟨_,hc (previous j),h.2⟩⟩
  have hmid := common (midpoint_mem_cells x y j)
  have hvertex := common ⟨vertex_mem_cell x y j, vertex_mem_cell x y (previous j)⟩
  obtain ⟨a,k,hml,hsep⟩ := separatingLine_of_nonvertex (cells_disjoint hp hj)
    (piece_convex hp (f j)) (piece_convex hp (f (previous j))) hmid (midpoint_nonlattice x y j)
  have hv : latticePoint x y ∈ a.line k := by
    rcases hsep with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact le_antisymm (h₀ hvertex.1) (h₁ hvertex.2)
    · exact le_antisymm (h₁ hvertex.2) (h₀ hvertex.1)
  obtain ⟨rfl,rfl⟩ := axis_level_of_ray hv hml
  have side_eq {t : Fin 6} {b : Bool}
      (hsub : Interfaces.piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j)) b) :
      triangleSide t (rayAxis j) = b :=
    distinct_side _ _ (center_has_side x y t (rayAxis j)) (hsub (center_in_piece (hc t)))
  have aligned {t : Fin 6} {b : Bool}
      (hsub : Interfaces.piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j)) b) :
      Interfaces.piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j))
        (triangleSide t (rayAxis j)) := side_eq hsub ▸ hsub
  rcases hsep with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact ⟨aligned (b := false) h₀, aligned (b := true) h₁⟩
  · exact ⟨aligned (b := true) h₀, aligned (b := false) h₁⟩

private theorem support_of_coloring {B : Bounds} {x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : Partitions B p) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t)) {i a : Fin 3}
    {b : Bool} (h : supports f i a b) :
    Interfaces.piece p i ⊆ side (axisOf a) (level x y a) b := by
  obtain ⟨j,rfl,hj,he⟩ := h
  have hsub := ray_support hp hc hj
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hsub.1
  · exact hsub.2

private theorem coloring_compatible {B : Bounds} {x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : Partitions B p) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t)) :
    compatible f := by
  intro j t hj
  have hsub := ray_support hp hc hj
  have hct := center_in_piece (hc t)
  have ht := center_has_side x y t (rayAxis j)
  exact ⟨fun h => distinct_side _ _ ht (hsub.1 (h ▸ hct)),
    fun h => distinct_side _ _ ht (hsub.2 (h ▸ hct))⟩

private theorem interior_coloring {B : Bounds} {x y : ℤ} {p : Pieces} (hp : Partitions B p)
    (hxy : latticePoint x y ∈ interior B.region) (htr : ∀ i : Fin 3, latticePoint x y ∈ Interfaces.piece p i) :
    ∃ f : Fin 6 → Fin 3, (∀ j : Fin 6, incidentCell x y j ∈ cells p (f j)) ∧
      (∀ i : Fin 3, ∃ j : Fin 6, f j = i) := by
  classical
  have hcol (j : Fin 6) : ∃ i : Fin 3, incidentCell x y j ∈ cells p i := by
    have hh := (B.mem_cells _).2
      (B.whole_of_strict_mem _ (Bounds.strict_eq_interior_region B ▸ hxy) (vertex_mem_cell x y j))
    rw [← hp.1] at hh
    rcases Finset.mem_union.mp hh with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  choose f hf using hcol
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨c,hc,hxyc⟩ := mem_real.mp (htr i)
  obtain ⟨j,rfl⟩ := cell_incident hxyc
  refine ⟨j,?_⟩
  by_contra h
  exact Finset.disjoint_left.mp (cells_disjoint hp h) (hf j) hc

private theorem fill_sector {B : Bounds} {S T U : Set Plane} {a c : Axis} {k l : ℤ} {b d : Bool}
    (hcover : B.region ⊆ S ∪ T ∪ U) (hHex : S ⊆ B.region)
    (hclosed : IsClosed S) (hne : (interior S).Nonempty)
    (hSa : S ⊆ side a k b) (hSc : S ⊆ side c l d)
    (hT : T ⊆ side a k (!b)) (hU : U ⊆ side c l (!d)) :
    S = B.region ∩ side a k b ∩ side c l d := by
  refine Subset.antisymm (fun _ h => ⟨⟨hHex h,hSa h⟩,hSc h⟩) ?_
  obtain ⟨q,hq⟩ := hne
  intro w hw
  apply close_openSegment hclosed (z := q)
  intro z hz
  have hzh := B.convex.openSegment_subset (hHex (interior_subset hq)) hw.1.1 hz
  rcases hcover hzh with (h | h) | h
  · exact h
  · exact (disjoint_left.mp (strictSide_excludes a k b)
      (openSegment_side (interior_of_side hSa hq) hw.1.2 hz) (hT h)).elim
  · exact (disjoint_left.mp (strictSide_excludes c l d)
      (openSegment_side (interior_of_side hSc hq) hw.2 hz) (hU h)).elim

private theorem yForm_of_supports {B : Bounds} {x y : ℤ} {p : Pieces} (hp : Partitions B p)
    (hxy : latticePoint x y ∈ interior B.region) (σ : Equiv.Perm (Fin 3)) (o : Bool)
    (h₀y : Interfaces.piece p (σ 0) ⊆ side .y y (!o)) (h₀s : Interfaces.piece p (σ 0) ⊆ side .sum (x+y) (!o))
    (h₁x : Interfaces.piece p (σ 1) ⊆ side .x x o) (h₁s : Interfaces.piece p (σ 1) ⊆ side .sum (x+y) o)
    (h₂x : Interfaces.piece p (σ 2) ⊆ side .x x (!o)) (h₂y : Interfaces.piece p (σ 2) ⊆ side .y y o) :
    YForm B p := by
  have hcov := (perm_cover hp σ).ge
  have fill {i j k : Fin 3} {a c : Axis} {u v : ℤ} {b d : Bool}
      (hc : B.region ⊆ Interfaces.piece p (σ i) ∪ Interfaces.piece p (σ j) ∪ Interfaces.piece p (σ k))
      (ha : Interfaces.piece p (σ i) ⊆ side a u b) (hb : Interfaces.piece p (σ i) ⊆ side c v d)
      (hj : Interfaces.piece p (σ j) ⊆ side a u (!b)) (hk : Interfaces.piece p (σ k) ⊆ side c v (!d)) :
      Interfaces.piece p (σ i) = B.region ∩ side a u b ∩ side c v d := by
    obtain ⟨cell,hcell⟩ := cells_nonempty hp (σ i)
    exact fill_sector hc (piece_subset_bounds hp (σ i)) (closed_real (cells p (σ i)))
      ⟨cell.center, center_interior hcell⟩ ha hb hj hk
  have h₀ := fill (i := 0) (j := 2) (k := 1) (by
    intro z hz
    have h := hcov hz
    simp only [mem_union] at h ⊢
    tauto) h₀y h₀s
    (by rw [Bool.not_not]; exact h₂y) (by rw [Bool.not_not]; exact h₁s)
  have h₁ := fill (i := 1) (j := 2) (k := 0) (by
    intro z hz
    have h := hcov hz
    simp only [mem_union] at h ⊢
    tauto) h₁x h₁s h₂x h₀s
  have h₂ := fill (i := 2) (j := 1) (k := 0) (by
    intro z hz
    have h := hcov hz
    simp only [mem_union] at h ⊢
    tauto) h₂x h₂y (by rw [Bool.not_not]; exact h₁x) h₀y
  exact ⟨σ,x,y,o,(Bounds.strict_eq_interior_region B).symm ▸ hxy,by cases o <;> exact ⟨h₀,h₁,h₂⟩⟩

/-- Any triple point is a lattice vertex and is the unique common point. -/
private theorem triple_lattice_and_unique {B : Bounds} {p : Pieces} (hp : Partitions B p)
    {z : Plane} (hz : ∀ i : Fin 3, z ∈ Interfaces.piece p i) :
    IsLatticePoint z ∧ ∀ w : Plane, (∀ i : Fin 3, w ∈ Interfaces.piece p i) → w = z := by
  obtain ⟨_,h₀₁,h₀₂,h₁₂,_,_,_,hc₀,hc₁,hc₂⟩ := hp
  have mem {w : Plane} (hw : ∀ i : Fin 3, w ∈ Interfaces.piece p i) :
      w ∈ realization p.first ∩ realization p.second ∩ realization p.third :=
    ⟨⟨hw 0,hw 1⟩,hw 2⟩
  rcases triple_interface h₀₁ h₀₂ h₁₂ hc₀ hc₁ hc₂ with hempty | ⟨v,hv,heq⟩
  · have h := mem hz
    rw [hempty] at h
    exact h.elim
  · have eqv {w : Plane} (hw : ∀ i : Fin 3, w ∈ Interfaces.piece p i) : w = v := by
      have h := mem hw
      rw [heq] at h
      exact mem_singleton_iff.mp h
    exact ⟨eqv hz ▸ hv,fun _ hw => (eqv hw).trans (eqv hz).symm⟩

/-- The six triangles at the interior triple vertex have block sizes
    3, 2, 1 in the T case and 2, 2, 2 in the Y case. -/
theorem classify_of_interiorTriple {B : Bounds} {p : Pieces}
    (hp : Partitions B p) (htr : HasInteriorTriple B p) :
    TwoChordForm B p ∨ YForm B p := by
  obtain ⟨z,hzh,hz⟩ := htr
  obtain ⟨x,y,rfl⟩ := (triple_lattice_and_unique hp hz).1
  obtain ⟨f,hf,hsurj⟩ := interior_coloring hp hzh hz
  have hsupp {i a : Fin 3} {b : Bool} (h : supports f i a b) :
      Interfaces.piece p i ⊆ side (axisOf a) (level x y a) b := support_of_coloring hp hf h
  rcases (chord_or_y triple_incidence_accepted f hsurj (coloring_compatible hp hf)).2 with
    ⟨_,⟨i,a,b,_,hi,hrest⟩⟩ | ⟨_,hy⟩
  · left
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨σ,hσ₀,_⟩ := perm_of_pair hj.symm
    apply twoChord_of_sides hp σ (a := axisOf a) (k := level x y a) (b := b)
    · exact hsupp (hσ₀.symm ▸ hi)
    · exact hsupp (hrest _ (hσ₀ ▸ ne_perm (by decide : (1 : Fin 3) ≠ 0)))
    · exact hsupp (hrest _ (hσ₀ ▸ ne_perm (by decide : (2 : Fin 3) ≠ 0)))
  · right
    obtain ⟨i,j,k,o,hij,hik,hjk,hi,hj,hk⟩ := hy
    obtain ⟨σ,e₀,e₁,e₂⟩ := perm_of_triple hij hik hjk
    apply yForm_of_supports hp hzh σ o
    · exact hsupp (e₀.symm ▸ hi.1)
    · exact hsupp (e₀.symm ▸ hi.2)
    · exact hsupp (e₁.symm ▸ hj.1)
    · exact hsupp (e₁.symm ▸ hj.2)
    · exact hsupp (e₂.symm ▸ hk.1)
    · exact hsupp (e₂.symm ▸ hk.2)


theorem classify {B : Bounds} {p : Pieces} (hp : Partitions B p) :
    TwoChordForm B p ∨ YForm B p := by
  by_cases ht : HasInteriorTriple B p
  · exact classify_of_interiorTriple hp ht
  · exact Or.inl (twoChord_of_noInteriorTriple hp ht)

end D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeBounds
