/- GID: D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic]
   utility: none
   digest: The quotient of a finite three-dimensional realization attaches
     the tetrahedra to its quotient two-skeleton. -/
import D5.S3.Geometry.Gluing.FiniteTwoSkeletonQuotient
import D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy

/-! The attaching maps and characteristic maps use the original barycentric coordinates. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ContinuousMap

namespace D5.S3.Geometry.FiniteThreeSkeletonQuotient

open FiniteConeCollapse (faceSimplex realization realization_mem_iff)
open FiniteConeUnionWedge (Collapse collapseMap realizationInclusion realization_intersection)
open FiniteSimplicialJoin (Space realizationCompactSpace)
open FiniteSimplexBoundarySphere (AmbientFace)
open FiniteSubcomplexCylinder (Subspace)
open FiniteTwoSkeletonQuotient (twoSkeleton core Triangle triangleChart EvaluatesOnCharts
  sphereBase sphereChart)
open Gluing.FiniteAttachmentHomotopy (Attachment simplicialInclusion)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K B : PreAbstractSimplicialComplex V}

/-- The indices are the four-vertex faces of the original complex. -/
abbrev Tetrahedron (K : PreAbstractSimplicialComplex V) :=
  {s : Finset V // s ∈ K ∧ s.card = 4}

/-- The closed simplex on the original four vertices, with all its nonempty subfaces. -/
def cell (i : Tetrahedron K) : PreAbstractSimplicialComplex V where
  faces := {s | s ⊆ i.val ∧ s.Nonempty}
  isRelLowerSet_faces := fun {_} h => ⟨h.2, fun _ hsub hne => ⟨hsub.trans h.1, hne⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem cell_le (i : Tetrahedron K) : cell i ≤ K :=
  fun _ h => (K.isRelLowerSet_faces i.property.1).2 h.1 h.2

omit [Fintype V] [DecidableEq V] in
private theorem skeleton_le (K : PreAbstractSimplicialComplex V) : twoSkeleton K ≤ K :=
  fun _ h => h.1

/-- The boundary complex of the tetrahedron on the original vertex labels. -/
def boundary (i : Tetrahedron K) : PreAbstractSimplicialComplex V :=
  cell i ⊓ twoSkeleton K

omit [Fintype V] [DecidableEq V] in
/-- The boundary consists precisely of the nonempty proper subfaces. -/
theorem mem_boundary (i : Tetrahedron K) (s : Finset V) :
    s ∈ boundary i ↔ s ⊂ i.val ∧ s.Nonempty := by
  change (s ⊆ i.val ∧ s.Nonempty) ∧ (s ∈ K ∧ s.card ≤ 3) ↔ _
  constructor
  · rintro ⟨⟨hsub, hne⟩, _, hcard⟩
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, hne⟩
    rintro rfl
    have := i.property.2
    omega
  · rintro ⟨hsub, hne⟩
    have hc := Finset.card_lt_card hsub
    exact ⟨⟨hsub.subset, hne⟩, (K.isRelLowerSet_faces i.property.1).2 hsub.subset hne,
      by rw [i.property.2] at hc; omega⟩

/-- The tetrahedron chart includes the realization of the closed simplex into the ambient
complex. -/
def tetrahedronChart (i : Tetrahedron K) : C(Space (cell i), Space K) :=
  realizationInclusion (cell_le i)

/-- Include a boundary chart into the two-skeleton using the same coordinates. -/
def boundaryChart (i : Tetrahedron K) :
    C(Subspace (cell i) (boundary i), Space (twoSkeleton K)) :=
  ⟨fun a => realizationInclusion (show boundary i ≤ twoSkeleton K from inf_le_right)
    ⟨a.val.val, a.property⟩, continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _⟩

/-- A triangular subface parametrizes its part of the tetrahedron boundary. -/
def faceChart (i : Tetrahedron K) {s : Finset V} (hsi : s ⊆ i.val) (hs : s.card = 3) :
    C(AmbientFace s, Subspace (cell i) (boundary i)) := by
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hp : s ∈ boundary i := (mem_boundary i s).mpr
    ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsi, fun h =>
      (by have := congrArg Finset.card h; have := i.property.2; omega)⟩, hn⟩
  have mem (x : AmbientFace s) : x.val ∈ realization (boundary i) :=
    (realization_mem_iff _ _).mpr ⟨s, hp, x.property⟩
  exact ⟨fun x => ⟨realizationInclusion (show boundary i ≤ cell i from inf_le_left)
    ⟨x.val, mem x⟩, mem x⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The simultaneous attaching map to the quotient two-skeleton. -/
def attaching (K B : PreAbstractSimplicialComplex V) :
    C((Σ i : Tetrahedron K, Subspace (cell i) (boundary i)), Collapse (core K B)) :=
  ContinuousMap.sigma fun i => (collapseMap (core K B)).comp (boundaryChart i)

/-- The pushout uses the actual simplicial pairs of the tetrahedra and their boundaries. -/
abbrev Pushout (K B : PreAbstractSimplicialComplex V) : TopCat :=
  Attachment (simplicialInclusion (cell (K := K)) boundary) (attaching K B)

/-- On a surviving triangle the attaching map is its original quotient chart. -/
theorem attaching_triangle (i : Tetrahedron K) (t : Triangle K B) (h : t.val ⊆ i.val)
    (x : AmbientFace t.val) :
    attaching K B ⟨i, faceChart i h t.property.2.1 x⟩ =
      collapseMap (core K B) (triangleChart t x) := rfl

/-- On a triangle in the collapsed subcomplex the attaching map is the common core class. -/
theorem attaching_collapsed (i : Tetrahedron K) {s : Finset V} (hsi : s ⊆ i.val)
    (hs : s.card = 3) (hsB : s ∈ B) (x : AmbientFace s) (p : core K B) :
    attaching K B ⟨i, faceChart i hsi hs x⟩ = collapseMap (core K B) p := by
  exact Quotient.sound (Or.inr ⟨(realization_mem_iff B x.val).mpr ⟨s, hsB, x.property⟩,
    p.property⟩)

/-- Under the wedge presentation, a surviving triangular restriction is the corresponding
sphere chart followed by its wedge inclusion. -/
theorem wedge_attaching_triangle
    {e : Collapse (core K B) ≃ₜ CompactWedgeFiniteFactor.FamilyWedge (sphereBase (K := K) (B := B))}
    (he : EvaluatesOnCharts e) (i : Tetrahedron K) (t : Triangle K B) (h : t.val ⊆ i.val)
    (x : AmbientFace t.val) :
    e (attaching K B ⟨i, faceChart i h t.property.2.1 x⟩) =
      CompactWedgeFiniteFactor.point sphereBase t (sphereChart t x) :=
  he.apply_triangle t x

/-- Under the wedge presentation, the restriction on a collapsed triangle is the basepoint. -/
theorem wedge_attaching_collapsed
    {e : Collapse (core K B) ≃ₜ CompactWedgeFiniteFactor.FamilyWedge (sphereBase (K := K) (B := B))}
    (he : EvaluatesOnCharts e) (i : Tetrahedron K) {s : Finset V} (hsi : s ⊆ i.val)
    (hs : s.card = 3) (hsB : s ∈ B) (x : AmbientFace s) :
    e (attaching K B ⟨i, faceChart i hsi hs x⟩) = CompactWedgeFiniteFactor.base sphereBase :=
  he.apply_core _ ((realization_mem_iff B x.val).mpr ⟨s, hsB, x.property⟩)

private def skeletonChart (K : PreAbstractSimplicialComplex V) :
    C(Space (twoSkeleton K), Space K) :=
  realizationInclusion (skeleton_le K)

private def coverChart (K : PreAbstractSimplicialComplex V) :
    C(Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i)), Space K) :=
  ⟨Sum.elim (skeletonChart K) (fun a => tetrahedronChart a.1 a.2),
    (skeletonChart K).continuous.sumElim (continuous_sigma fun i =>
      (tetrahedronChart i).continuous)⟩

private theorem coverChart_quotient (hDim : ∀ s ∈ K, s.card ≤ 4) :
    IsQuotientMap (coverChart K) := by
  let := realizationCompactSpace (twoSkeleton K)
  let (i : Tetrahedron K) := realizationCompactSpace (cell i)
  refine (coverChart K).continuous.isClosedMap.isQuotientMap (coverChart K).continuous ?_
  intro x
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff K x.val).mp x.property
  by_cases h : s.card ≤ 3
  · exact ⟨Sum.inl ⟨x.val, (realization_mem_iff _ _).mpr ⟨s, ⟨hs, h⟩, hx⟩⟩,
      Subtype.ext rfl⟩
  · have hc := hDim s hs
    let i : Tetrahedron K := ⟨s, hs, by omega⟩
    have hi : s ∈ cell i := ⟨Finset.Subset.refl _, (K.isRelLowerSet_faces hs).1⟩
    exact ⟨Sum.inr ⟨i, ⟨x.val, (realization_mem_iff _ _).mpr ⟨s, hi, hx⟩⟩⟩,
      Subtype.ext rfl⟩

omit [Fintype V] in
private theorem cell_overlap [Finite V] {i j : Tetrahedron K} (hij : i ≠ j)
    {x : V → ℝ} (hi : x ∈ realization (cell i)) (hj : x ∈ realization (cell j)) :
    x ∈ realization (twoSkeleton K) := by
  let := Fintype.ofFinite V
  have hm : x ∈ realization (cell i ⊓ cell j) := by
    rw [realization_intersection]
    exact ⟨hi, hj⟩
  obtain ⟨s, hs, hxs⟩ := (realization_mem_iff _ _).mp hm
  change s ∈ cell i ∧ s ∈ cell j at hs
  have hsi : s ⊆ i.val := hs.1.1
  have hsj : s ⊆ j.val := hs.2.1
  have hcard : s.card ≤ 3 := by
    by_contra! h
    have ei : s = i.val := Finset.eq_of_subset_of_card_le hsi (by rw [i.property.2]; omega)
    have ej : s = j.val := Finset.eq_of_subset_of_card_le hsj (by rw [j.property.2]; omega)
    exact hij (Subtype.ext (ei.symm.trans ej))
  exact (realization_mem_iff _ _).mpr ⟨s, ⟨cell_le i hs.1, hcard⟩, hxs⟩

/-- The ambient quotient by the given subcomplex. -/
abbrev TotalQuotient (K B : PreAbstractSimplicialComplex V) :=
  Collapse (Subspace K B)

/-- The ambient quotient map on the quotient two-skeleton. -/
def quotientSkeleton (K B : PreAbstractSimplicialComplex V) :
    C(Collapse (core K B), TotalQuotient K B) := by
  let g := (collapseMap (Subspace K B)).comp (skeletonChart K)
  have respects (x y : Space (twoSkeleton K))
      (h : (FiniteConeUnionWedge.subsetSetoid (core K B)).r x y) : g x = g y := by
    rcases h with he | hcore
    · exact congrArg g he
    · exact Quotient.sound (Or.inr hcore)
  exact ⟨Quotient.lift g respects, continuous_quot_lift _ g.continuous⟩

/-- The characteristic maps of the tetrahedra into the ambient quotient. -/
def quotientCells (K B : PreAbstractSimplicialComplex V) :
    C((Σ i : Tetrahedron K, Space (cell i)), TotalQuotient K B) :=
  ContinuousMap.sigma fun i => (collapseMap (Subspace K B)).comp (tetrahedronChart i)

@[simp]
theorem quotientSkeleton_collapse (x : Space (twoSkeleton K)) :
    quotientSkeleton K B (collapseMap (core K B) x) =
      collapseMap (Subspace K B) (skeletonChart K x) := rfl

private theorem quotient_maps_agree (a : Σ i : Tetrahedron K, Subspace (cell i) (boundary i)) :
    quotientSkeleton K B (attaching K B a) =
      quotientCells K B (simplicialInclusion cell boundary a) := by
  rcases a with ⟨i, x⟩
  change quotientSkeleton K B (collapseMap (core K B) (boundaryChart i x)) =
    collapseMap (Subspace K B) (tetrahedronChart i x.val)
  rw [quotientSkeleton_collapse]
  rfl

private def quotientCover (K B : PreAbstractSimplicialComplex V) :
    C(Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i)), TotalQuotient K B) :=
  (collapseMap (Subspace K B)).comp (coverChart K)

private theorem quotientCover_quotient (hDim : ∀ s ∈ K, s.card ≤ 4) :
    IsQuotientMap (quotientCover K B) :=
  isQuotientMap_quotient_mk'.comp (coverChart_quotient hDim)

section Descend

variable {Z : Type*} [TopologicalSpace Z]
variable (b : C(Collapse (core K B), Z)) (d : C((Σ i : Tetrahedron K, Space (cell i)), Z))

private def localMap :
    C(Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i)), Z) :=
  ⟨Sum.elim (b.comp (collapseMap (core K B))) d,
    (b.comp (collapseMap (core K B))).continuous.sumElim d.continuous⟩

variable (agree : ∀ a, b (attaching K B a) = d (simplicialInclusion cell boundary a))
include agree

private theorem localMap_over_skeleton
    (a : Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i)))
    (x : Space (twoSkeleton K)) (h : (coverChart K a).val = x.val) :
    localMap b d a = b (collapseMap (core K B) x) := by
  rcases a with y | ⟨i, y⟩
  · exact congrArg (b.comp (collapseMap (core K B))) (Subtype.ext h)
  · have hy : y.val ∈ realization (boundary i) := by
      change y.val = x.val at h
      rw [boundary, realization_intersection]
      exact ⟨y.property, h.symm ▸ x.property⟩
    let a : Subspace (cell i) (boundary i) := ⟨y, hy⟩
    have e : boundaryChart i a = x := Subtype.ext h
    have ha := agree ⟨i, a⟩
    change b (collapseMap (core K B) (boundaryChart i a)) = d ⟨i, y⟩ at ha
    rw [e] at ha
    exact ha.symm

private theorem localMap_factors (hB : B ≤ twoSkeleton K) :
    Function.FactorsThrough (localMap b d) (quotientCover K B) := by
  intro a a' h
  rcases Quotient.exact h with hsame | ⟨ha, ha'⟩
  · have e := congrArg Subtype.val hsame
    by_cases hx : (coverChart K a).val ∈ realization (twoSkeleton K)
    · let x : Space (twoSkeleton K) := ⟨(coverChart K a).val, hx⟩
      exact (localMap_over_skeleton b d agree a x rfl).trans
        (localMap_over_skeleton b d agree a' x e.symm).symm
    · rcases a with x | ⟨i, x⟩
      · exact (hx x.property).elim
      rcases a' with y | ⟨j, y⟩
      · exact (hx (e.symm ▸ y.property)).elim
      change x.val = y.val at e
      by_cases hij : i = j
      · subst j
        have hxy : x = y := Subtype.ext e
        subst y
        rfl
      · exact (hx (cell_overlap hij x.property (e.symm ▸ y.property))).elim
  · let x := realizationInclusion hB ⟨(coverChart K a).val, ha⟩
    let y := realizationInclusion hB ⟨(coverChart K a').val, ha'⟩
    have e : collapseMap (core K B) x = collapseMap (core K B) y :=
      Quotient.sound (Or.inr ⟨ha, ha'⟩)
    exact (localMap_over_skeleton b d agree a x rfl).trans
      ((congrArg b e).trans (localMap_over_skeleton b d agree a' y rfl).symm)

private def descend (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K) :
    C(TotalQuotient K B, Z) :=
  (quotientCover_quotient hDim).lift (localMap b d) (localMap_factors b d agree hB)

private theorem descend_cover (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K)
    (a : Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i))) :
    descend b d agree hDim hB (quotientCover K B a) = localMap b d a :=
  congrArg (fun f : C(Space (twoSkeleton K) ⊕ (Σ i : Tetrahedron K, Space (cell i)), Z) => f a)
    ((quotientCover_quotient hDim).lift_comp (localMap b d) (localMap_factors b d agree hB))

end Descend

/-- The quotient two-skeleton and the four-face charts give a pushout square in topological
spaces. The dimension bound covers the ambient realization, and the subcomplex condition
puts every collapsed point in the base of the square. -/
theorem isPushout (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K) :
    IsPushout (TopCat.ofHom (attaching K B))
      (TopCat.ofHom (simplicialInclusion (cell (K := K)) boundary))
      (TopCat.ofHom (quotientSkeleton K B)) (TopCat.ofHom (quotientCells K B)) := by
  have commutes :
      TopCat.ofHom (attaching K B) ≫ TopCat.ofHom (quotientSkeleton K B) =
        TopCat.ofHom (simplicialInclusion (cell (K := K)) boundary) ≫
          TopCat.ofHom (quotientCells K B) := by
    apply TopCat.ext
    exact quotient_maps_agree
  let c := PushoutCocone.mk _ _ commutes
  apply IsPushout.of_isColimit (c := c)
  refine PushoutCocone.isColimitAux' c fun s => ?_
  have agree (a) : s.inl (attaching K B a) = s.inr (simplicialInclusion cell boundary a) :=
    congrArg (fun f => f a) s.condition
  let g := descend s.inl.hom s.inr.hom agree hDim hB
  have left : c.inl ≫ TopCat.ofHom g = s.inl := by
    apply TopCat.ext
    intro z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    change g (quotientSkeleton K B (collapseMap (core K B) x)) =
      s.inl (collapseMap (core K B) x)
    rw [quotientSkeleton_collapse]
    exact descend_cover s.inl.hom s.inr.hom agree hDim hB (Sum.inl x)
  have right : c.inr ≫ TopCat.ofHom g = s.inr := by
    apply TopCat.ext
    intro a
    exact descend_cover s.inl.hom s.inr.hom agree hDim hB (Sum.inr a)
  refine ⟨TopCat.ofHom g, left, right, ?_⟩
  intro m hmLeft hmRight
  apply TopCat.ext
  intro z
  obtain ⟨a, rfl⟩ := (quotientCover_quotient (B := B) hDim).surjective z
  rcases a with x | a
  · have h := congrArg (fun f => f (collapseMap (core K B) x)) (hmLeft.trans left.symm)
    change m (quotientSkeleton K B (collapseMap (core K B) x)) =
      g (quotientSkeleton K B (collapseMap (core K B) x)) at h
    rw [quotientSkeleton_collapse] at h
    exact h
  · exact congrArg (fun f => f a) (hmRight.trans right.symm)

/-- The ambient quotient is homeomorphic to the simultaneous attachment of the tetrahedra
to the quotient two-skeleton. -/
def homeomorph (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K) :
    TotalQuotient K B ≃ₜ (Pushout K B : Type _) :=
  TopCat.homeoOfIso (isPushout hDim hB).isoPushout

/-- The canonical homeomorphism carries the quotient two-skeleton to the base of the pushout. -/
theorem homeomorph_skeleton (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K)
    (x : Collapse (core K B)) :
    homeomorph hDim hB (quotientSkeleton K B x) =
      (pushout.inl (TopCat.ofHom (attaching K B))
        (TopCat.ofHom (simplicialInclusion cell boundary))) x :=
  congrArg (fun f => f x) (isPushout hDim hB).inl_isoPushout_hom

/-- The canonical homeomorphism carries each tetrahedron chart to its cell in the pushout. -/
theorem homeomorph_cell (hDim : ∀ s ∈ K, s.card ≤ 4) (hB : B ≤ twoSkeleton K)
    (i : Tetrahedron K) (x : Space (cell i)) :
    homeomorph hDim hB (quotientCells K B ⟨i, x⟩) =
      (pushout.inr (TopCat.ofHom (attaching K B))
        (TopCat.ofHom (simplicialInclusion cell boundary))) ⟨i, x⟩ :=
  congrArg (fun f => f ⟨i, x⟩) (isPushout hDim hB).inr_isoPushout_hom

#print axioms homeomorph
#print axioms homeomorph_skeleton
#print axioms homeomorph_cell
#print axioms attaching_triangle
#print axioms attaching_collapsed
#print axioms wedge_attaching_triangle
#print axioms wedge_attaching_collapsed

end D5.S3.Geometry.FiniteThreeSkeletonQuotient
