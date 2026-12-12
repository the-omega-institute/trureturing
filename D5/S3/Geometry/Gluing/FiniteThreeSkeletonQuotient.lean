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

end D5.S3.Geometry.FiniteThreeSkeletonQuotient
