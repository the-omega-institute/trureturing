/- GID: D5/S3/Geometry/Polygons/Roldan/InteriorTriple
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Classification from the incident triangles at an interior triple point. -/

import D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple
import D5.S3.Geometry.Polygons.Roldan.TripleIncidenceChecker

/-! Classification from the incident triangles at an interior triple point. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Classification

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

open _root_.D5.S3.Geometry.Polygons.Roldan.TripleIncidence

private def axisOf : Fin 3 → Axis := ![.x,.y,.sum]
private def level (x y : ℤ) : Fin 3 → ℤ := ![x,y,x+y]

private def incidentCell (x y : ℤ) : Fin 6 → Cell :=
  ![⟨x,y,false⟩, ⟨x-1,y,true⟩, ⟨x-1,y,false⟩, ⟨x-1,y-1,true⟩,
    ⟨x,y-1,false⟩, ⟨x,y-1,true⟩]

private noncomputable def rayMidpoint (x y : ℤ) : Fin 6 → Plane :=
  ![(↑x+1/2,↑y), (↑x,↑y+1/2), (↑x-1/2,↑y+1/2),
    (↑x-1/2,↑y), (↑x,↑y-1/2), (↑x+1/2,↑y-1/2)]

private theorem vertex_mem_cell (x y : ℤ) (j : Fin 6) :
    latticePoint x y ∈ (incidentCell x y j).region := by
  fin_cases j <;>
    norm_num [latticePoint, incidentCell, Cell.region, Cell.bounds, Bounds.region,
      between, Cell.bit] <;> (repeat' constructor) <;> linarith

private theorem midpoint_mem_cells (x y : ℤ) (j : Fin 6) :
    rayMidpoint x y j ∈ (incidentCell x y j).region ∩ (incidentCell x y (previous j)).region := by
  fin_cases j <;>
    norm_num [rayMidpoint, incidentCell, previous, Cell.region, Cell.bounds, Bounds.region,
      between, Cell.bit] <;> (repeat' constructor) <;> linarith

private theorem cell_incident {x y : ℤ} {c : Cell} (hc : latticePoint x y ∈ c.region) :
    ∃ j : Fin 6, incidentCell x y j = c := by
  obtain ⟨u,v,b⟩ := c
  have h : (u : ℝ) ≤ x ∧ (x : ℝ) ≤ ↑(u+1 : ℤ) ∧
      (v : ℝ) ≤ y ∧ (y : ℝ) ≤ ↑(v+1 : ℤ) ∧
      ↑(u+v+Cell.bit ⟨u,v,b⟩ : ℤ) ≤ ((x+y : ℤ) : ℝ) ∧
      ((x+y : ℤ) : ℝ) ≤ ↑(u+v+Cell.bit ⟨u,v,b⟩+1 : ℤ) := by
    simpa only [latticePoint, Cell.region, Cell.bounds, Bounds.region, mem_ofPred_eq, between,
      Int.cast_add, Int.cast_one] using
      And.intro hc.1.1 (And.intro hc.1.2 (And.intro hc.2.1.1
        (And.intro hc.2.1.2 hc.2.2)))
  have hu : u = x ∨ u = x-1 := by
    have hl : u ≤ x := by exact_mod_cast h.1
    have hh : x ≤ u+1 := by exact_mod_cast h.2.1
    omega
  have hv : v = y ∨ v = y-1 := by
    have hl : v ≤ y := by exact_mod_cast h.2.2.1
    have hh : y ≤ v+1 := by exact_mod_cast h.2.2.2.1
    omega
  have hsl : u+v+Cell.bit ⟨u,v,b⟩ ≤ x+y := by exact_mod_cast h.2.2.2.2.1
  have hsu : x+y ≤ u+v+Cell.bit ⟨u,v,b⟩+1 := by exact_mod_cast h.2.2.2.2.2
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> cases b
  all_goals
    first
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨5,rfl⟩
    | simp [Cell.bit] at hsl hsu
  all_goals omega

private theorem midpoint_nonlattice (x y : ℤ) (j : Fin 6) :
    ¬ IsLatticePoint (rayMidpoint x y j) := by
  rintro ⟨u,v,h⟩
  have noHalf (a b : ℤ) (d : ℤ) (hd : d = 1 ∨ d = -1)
      (he : (a : ℝ) + ↑d/2 = b) : False := by
    have hab : 2*a+d = 2*b := by
      exact_mod_cast (show (2 : ℝ)*↑a + ↑d = 2*↑b by linarith)
    omega
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases j <;> norm_num [rayMidpoint, latticePoint] at hx hy
  all_goals
    first
    | exact noHalf x u 1 (Or.inl rfl) (by simpa using hx)
    | exact noHalf x u (-1) (Or.inr rfl) (by push_cast; linarith)
    | exact noHalf y v 1 (Or.inl rfl) (by simpa using hy)
    | exact noHalf y v (-1) (Or.inr rfl) (by push_cast; linarith)

private theorem axis_level_of_ray {x y : ℤ} {j : Fin 6} {a : Axis} {k : ℤ}
    (hvertex : latticePoint x y ∈ a.line k)
    (hmid : rayMidpoint x y j ∈ a.line k) :
    a = axisOf (rayAxis j) ∧ k = level x y (rayAxis j) := by
  fin_cases j <;> cases a <;>
    norm_num [Axis.line, Axis.coord, rayMidpoint, latticePoint, axisOf, rayAxis, level]
      at hvertex hmid ⊢
  all_goals
    first
    | exact_mod_cast hvertex.symm
    | subst k; linarith
    | linarith

private theorem center_has_side (x y : ℤ) (j : Fin 6) (a : Fin 3) :
    (incidentCell x y j).center ∈ strictSide (axisOf a) (level x y a) (triangleSide j a) := by
  fin_cases j <;> fin_cases a <;>
    norm_num [incidentCell, axisOf, level, triangleSide, strictSide, Axis.coord, Cell.center,
      Cell.bit] <;> linarith

private theorem distinct_side (a : Axis) (k : ℤ) {u v : Bool} {z : Plane}
    (hu : z ∈ strictSide a k u) (hv : z ∈ side a k v) : u = v := by
  cases u <;> cases v <;> try rfl
  · exact (disjoint_left.mp (strictSide_excludes a k false) hu hv).elim
  · exact (disjoint_left.mp (strictSide_excludes a k true) hu hv).elim

private theorem ray_support {n x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : p.Partitions n) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t))
    {j : Fin 6} (hj : f j ≠ f (previous j)) :
    let a := rayAxis j
    piece p (f j) ⊆ side (axisOf a) (level x y a) (triangleSide j a) ∧
      piece p (f (previous j)) ⊆ side (axisOf a) (level x y a) (triangleSide (previous j) a) := by
  have common {z : Plane}
      (h : z ∈ (incidentCell x y j).region ∩ (incidentCell x y (previous j)).region) :
      z ∈ piece p (f j) ∩ piece p (f (previous j)) :=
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
      (hsub : piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j)) b) :
      triangleSide t (rayAxis j) = b :=
    distinct_side _ _ (center_has_side x y t (rayAxis j)) (hsub (center_in_piece (hc t)))
  have aligned {t : Fin 6} {b : Bool}
      (hsub : piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j)) b) :
      piece p (f t) ⊆ side (axisOf (rayAxis j)) (level x y (rayAxis j))
        (triangleSide t (rayAxis j)) := side_eq hsub ▸ hsub
  rcases hsep with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact ⟨aligned (b := false) h₀, aligned (b := true) h₁⟩
  · exact ⟨aligned (b := true) h₀, aligned (b := false) h₁⟩

private theorem support_of_coloring {n x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : p.Partitions n) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t)) {i a : Fin 3}
    {b : Bool} (h : supports f i a b) :
    piece p i ⊆ side (axisOf a) (level x y a) b := by
  obtain ⟨j,rfl,hj,he⟩ := h
  have hsub := ray_support hp hc hj
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hsub.1
  · exact hsub.2

private theorem coloring_compatible {n x y : ℤ} {p : Pieces} {f : Fin 6 → Fin 3}
    (hp : p.Partitions n) (hc : ∀ t : Fin 6, incidentCell x y t ∈ cells p (f t)) :
    compatible f := by
  intro j t hj
  have hsub := ray_support hp hc hj
  have hct := center_in_piece (hc t)
  have ht := center_has_side x y t (rayAxis j)
  exact ⟨fun h => distinct_side _ _ ht (hsub.1 (h ▸ hct)),
    fun h => distinct_side _ _ ht (hsub.2 (h ▸ hct))⟩

private theorem interior_coloring {n x y : ℤ} {p : Pieces} (hp : p.Partitions n)
    (hxy : latticePoint x y ∈ (hex n).strict) (htr : ∀ i : Fin 3, latticePoint x y ∈ piece p i) :
    ∃ f : Fin 6 → Fin 3, (∀ j : Fin 6, incidentCell x y j ∈ cells p (f j)) ∧
      (∀ i : Fin 3, ∃ j : Fin 6, f j = i) := by
  classical
  have hcol (j : Fin 6) : ∃ i : Fin 3, incidentCell x y j ∈ cells p i := by
    have hh := ((hex n).mem_cells _).2
      ((hex n).whole_of_strict_mem _ hxy (vertex_mem_cell x y j))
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

private theorem perm_of_triple {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  obtain ⟨σ,hi,hj⟩ := perm_of_pair hij
  obtain ⟨v,rfl⟩ := σ.surjective k
  refine ⟨σ,hi,hj,?_⟩
  fin_cases v
  · exact (hik hi.symm).elim
  · exact (hjk hj.symm).elim
  · rfl

private theorem fill_sector {n : ℤ} {S T U : Set Plane} {a c : Axis} {k l : ℤ} {b d : Bool}
    (hcover : (hex n).region ⊆ S ∪ T ∪ U) (hHex : S ⊆ (hex n).region)
    (hclosed : IsClosed S) (hne : (interior S).Nonempty)
    (hSa : S ⊆ side a k b) (hSc : S ⊆ side c l d)
    (hT : T ⊆ side a k (!b)) (hU : U ⊆ side c l (!d)) :
    S = (hex n).region ∩ side a k b ∩ side c l d := by
  refine Subset.antisymm (fun _ h => ⟨⟨hHex h,hSa h⟩,hSc h⟩) ?_
  obtain ⟨q,hq⟩ := hne
  intro w hw
  apply close_openSegment hclosed (z := q)
  intro z hz
  have hzh := (hex n).convex.openSegment_subset (hHex (interior_subset hq)) hw.1.1 hz
  rcases hcover hzh with (h | h) | h
  · exact h
  · exact (disjoint_left.mp (strictSide_excludes a k b)
      (openSegment_side (interior_of_side hSa hq) hw.1.2 hz) (hT h)).elim
  · exact (disjoint_left.mp (strictSide_excludes c l d)
      (openSegment_side (interior_of_side hSc hq) hw.2 hz) (hU h)).elim

private theorem yForm_of_supports {n x y : ℤ} {p : Pieces} (hn : 0 < n) (hp : p.Partitions n)
    (hxy : latticePoint x y ∈ (hex n).strict) (σ : Equiv.Perm (Fin 3)) (o : Bool)
    (h₀y : piece p (σ 0) ⊆ side .y y (!o)) (h₀s : piece p (σ 0) ⊆ side .sum (x+y) (!o))
    (h₁x : piece p (σ 1) ⊆ side .x x o) (h₁s : piece p (σ 1) ⊆ side .sum (x+y) o)
    (h₂x : piece p (σ 2) ⊆ side .x x (!o)) (h₂y : piece p (σ 2) ⊆ side .y y o) :
    YForm n p := by
  have hcov := (perm_cover hn hp σ).ge
  have fill {i j k : Fin 3} {a c : Axis} {u v : ℤ} {b d : Bool}
      (hc : (hex n).region ⊆ piece p (σ i) ∪ piece p (σ j) ∪ piece p (σ k))
      (ha : piece p (σ i) ⊆ side a u b) (hb : piece p (σ i) ⊆ side c v d)
      (hj : piece p (σ j) ⊆ side a u (!b)) (hk : piece p (σ k) ⊆ side c v (!d)) :
      piece p (σ i) = (hex n).region ∩ side a u b ∩ side c v d := by
    obtain ⟨cell,hcell⟩ := cells_nonempty hp (σ i)
    exact fill_sector hc (piece_subset_hex hn hp (σ i)) (closed_real (cells p (σ i)))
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
  exact ⟨σ,x,y,o,hxy,by cases o <;> exact ⟨h₀,h₁,h₂⟩⟩

/-- Any triple point is a lattice vertex and is the unique common point. -/
private theorem triple_lattice_and_unique {n : ℤ} {p : Pieces} (hp : p.Partitions n)
    {z : Plane} (hz : ∀ i : Fin 3, z ∈ piece p i) :
    IsLatticePoint z ∧ ∀ w : Plane, (∀ i : Fin 3, w ∈ piece p i) → w = z := by
  obtain ⟨_,h₀₁,h₀₂,h₁₂,_,_,_,hc₀,hc₁,hc₂⟩ := hp
  have mem {w : Plane} (hw : ∀ i : Fin 3, w ∈ piece p i) :
      w ∈ realization p.first ∩ realization p.second ∩ realization p.third :=
    ⟨⟨hw 0,hw 1⟩,hw 2⟩
  rcases triple_interface h₀₁ h₀₂ h₁₂ hc₀ hc₁ hc₂ with hempty | ⟨v,hv,heq⟩
  · have h := mem hz
    rw [hempty] at h
    exact h.elim
  · have eqv {w : Plane} (hw : ∀ i : Fin 3, w ∈ piece p i) : w = v := by
      have h := mem hw
      rw [heq] at h
      exact mem_singleton_iff.mp h
    exact ⟨eqv hz ▸ hv,fun _ hw => (eqv hw).trans (eqv hz).symm⟩

/-- The six triangles at the interior triple vertex have block sizes
    3, 2, 1 in the T case and 2, 2, 2 in the Y case. -/
theorem classify_of_interiorTriple {n : ℤ} {p : Pieces}
    (hn : 0 < n) (hp : p.Partitions n) (htr : HasInteriorTriple n p) :
    TwoChordForm n p ∨ YForm n p := by
  obtain ⟨z,hzh,hz⟩ := htr
  obtain ⟨x,y,rfl⟩ := (triple_lattice_and_unique hp hz).1
  obtain ⟨f,hf,hsurj⟩ := interior_coloring hp hzh hz
  have hsupp {i a : Fin 3} {b : Bool} (h : supports f i a b) :
      piece p i ⊆ side (axisOf a) (level x y a) b := support_of_coloring hp hf h
  rcases (chord_or_y triple_incidence_accepted f hsurj (coloring_compatible hp hf)).2 with
    ⟨_,⟨i,a,b,_,hi,hrest⟩⟩ | ⟨_,hy⟩
  · left
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨σ,hσ₀,_⟩ := perm_of_pair hj.symm
    apply twoChord_of_sides hn hp σ (a := axisOf a) (k := level x y a) (b := b)
    · exact hsupp (hσ₀.symm ▸ hi)
    · exact hsupp (hrest _ (hσ₀ ▸ ne_perm (by decide : (1 : Fin 3) ≠ 0)))
    · exact hsupp (hrest _ (hσ₀ ▸ ne_perm (by decide : (2 : Fin 3) ≠ 0)))
  · right
    obtain ⟨i,j,k,o,hij,hik,hjk,hi,hj,hk⟩ := hy
    obtain ⟨σ,e₀,e₁,e₂⟩ := perm_of_triple hij hik hjk
    apply yForm_of_supports hn hp hzh σ o
    · exact hsupp (e₀.symm ▸ hi.1)
    · exact hsupp (e₀.symm ▸ hi.2)
    · exact hsupp (e₁.symm ▸ hj.1)
    · exact hsupp (e₁.symm ▸ hj.2)
    · exact hsupp (e₂.symm ▸ hk.1)
    · exact hsupp (e₂.symm ▸ hk.2)

end D5.S3.Geometry.Polygons.Roldan.Classification
