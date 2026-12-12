/- GID: D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-skeleton modulo its lower faces is a wedge indexed by the surviving triangles. -/
import D5.S3.Geometry.FiniteAttachmentQuotient
import D5.S3.Geometry.FiniteSimplexBoundarySphere
import D5.S3.Geometry.CompactWedgeFiniteFactor
import D5.S3.Geometry.FiniteVertexCylinder

/-! The quotient is formed in the coordinate realization of the two-skeleton.
The collapsed set is the intersection with the realization of the given subcomplex. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace D5.S3.Geometry.FiniteTwoSkeletonQuotient

open FiniteConeCollapse FiniteConeUnionWedge FiniteSimplexBoundarySphere
open FiniteSimplicialJoin (Space realizationCompactSpace)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The nonempty faces of cardinality at most three, on the original vertex labels. -/
def twoSkeleton (K : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K ∧ s.card ≤ 3}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨(K.isRelLowerSet_faces hs.1).1, fun t hts ht =>
      ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, (Finset.card_le_card hts).trans hs.2⟩⟩

/-- The part of the realization of the subcomplex inside the two-skeleton. -/
def core (K B : PreAbstractSimplicialComplex V) : Set (Space (twoSkeleton K)) :=
  {x | x.val ∈ realization B}

/-- Each index is a triangle of the ambient complex outside the subcomplex. -/
abbrev Triangle (K B : PreAbstractSimplicialComplex V) :=
  {s : Finset V // s ∈ K ∧ s.card = 3 ∧ s ∉ B}

/-- The original barycentric coordinates of a triangle in the two-skeleton. -/
def triangleChart {K B : PreAbstractSimplicialComplex V} (i : Triangle K B) :
    C(AmbientFace i.val, Space (twoSkeleton K)) :=
  ⟨fun x => ⟨x.val, (realization_mem_iff _ _).2
    ⟨i.val, ⟨i.property.1, i.property.2.1.le⟩, x.property⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

omit [Fintype V] in
private theorem core_closed [Finite V] (K B : PreAbstractSimplicialComplex V) :
    IsClosed (core K B) := by
  let := Fintype.ofFinite V
  let := realizationCompactSpace B
  have h : IsCompact (realization B) := isCompact_iff_compactSpace.mpr inferInstance
  exact h.isClosed.preimage continuous_subtype_val

omit [DecidableEq V] in
private def barycentricSupport (x : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => x v ≠ 0)

omit [DecidableEq V] in
private theorem support_subset {x : V → ℝ} {s : Finset V} (hx : x ∈ faceSimplex s) :
    barycentricSupport x ⊆ s := by
  classical
  intro v hv
  by_contra h
  exact (Finset.mem_filter.mp hv).2 (hx.2.2 v h)

omit [DecidableEq V] in
private theorem mem_support_simplex {x : V → ℝ} {s : Finset V} (hx : x ∈ faceSimplex s) :
    x ∈ faceSimplex (barycentricSupport x) := by
  classical
  refine ⟨hx.1, hx.2.1, fun v hv => ?_⟩
  by_contra h
  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)

omit [DecidableEq V] in
private theorem support_nonempty {x : V → ℝ} {s : Finset V} (hx : x ∈ faceSimplex s) :
    (barycentricSupport x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hz : x = 0 := funext fun v =>
    (mem_support_simplex hx).2.2 v (by rw [h]; exact Finset.notMem_empty v)
  have hs := hx.2.1
  rw [hz] at hs
  simp at hs

omit [DecidableEq V] in
private theorem support_mem {K : PreAbstractSimplicialComplex V} {s : Finset V}
    {x : V → ℝ} (hs : s ∈ K) (hx : x ∈ faceSimplex s) :
    barycentricSupport x ∈ K :=
  (K.isRelLowerSet_faces hs).2 (support_subset hx) (support_nonempty hx)

private theorem triangle_core_iff {K B : PreAbstractSimplicialComplex V}
    (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B)
    (i : Triangle K B) (x : AmbientFace i.val) :
    triangleChart i x ∈ core K B ↔ faceBoundary i.val x := by
  classical
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (realization_mem_iff B x.val).1 hx
    by_contra h
    have he : barycentricSupport x.val = i.val := by
      apply Finset.Subset.antisymm (support_subset x.property)
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hz => h ⟨v, hv, hz⟩⟩
    exact i.property.2.2 (he ▸ support_mem hs hxs)
  · rintro ⟨v, hv, hz⟩
    have hstrict : barycentricSupport x.val ⊂ i.val := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨support_subset x.property, ?_⟩
      intro he
      have hmem : v ∈ barycentricSupport x.val := he.symm ▸ hv
      exact (Finset.mem_filter.mp hmem).2 hz
    have hcard := Finset.card_lt_card hstrict
    rw [i.property.2.1] at hcard
    exact (realization_mem_iff B x.val).2 ⟨barycentricSupport x.val,
      hLow _ (support_mem i.property.1 x.property) (by omega), mem_support_simplex x.property⟩

private theorem triangle_overlap {K B : PreAbstractSimplicialComplex V}
    (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B)
    {i j : Triangle K B} (hij : i ≠ j) (x : AmbientFace i.val) (y : AmbientFace j.val)
    (hxy : triangleChart i x = triangleChart j y) : triangleChart i x ∈ core K B := by
  classical
  have hnot : ¬ i.val ⊆ j.val := fun hsub =>
    hij (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (by rw [i.property.2.1, j.property.2.1])))
  obtain ⟨v, hv, hvj⟩ : ∃ v ∈ i.val, v ∉ j.val := by
    by_contra h
    exact hnot (fun v hv => by_contra fun hvj => h ⟨v, hv, hvj⟩)
  have hcoords : x.val = y.val := congrArg Subtype.val hxy
  exact (triangle_core_iff hLow i x).2 ⟨v, hv, hcoords ▸ y.property.2.2 v hvj⟩

private theorem triangle_cover {K B : PreAbstractSimplicialComplex V}
    (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B) (x : Space (twoSkeleton K)) :
    x ∈ core K B ∨ ∃ i : Triangle K B, ∃ d, triangleChart i d = x := by
  classical
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff (twoSkeleton K) x.val).1 x.property
  change s ∈ K ∧ s.card ≤ 3 at hs
  by_cases hb : s ∈ B
  · exact Or.inl ((realization_mem_iff B x.val).2 ⟨s, hb, hx⟩)
  · have h : ¬ s.card ≤ 2 := fun hc => hb (hLow s hs.1 hc)
    exact Or.inr ⟨⟨s, hs.1, by omega, hb⟩, ⟨x.val, hx⟩, rfl⟩

omit [DecidableEq V] in
private theorem triangle_compact (s : Finset V) : IsCompact (faceSimplex s) := by
  classical
  rw [faceSimplex_eq_convexHull]
  exact (s.finite_toSet.image _).isCompact_convexHull ℝ

open EuclideanSphereJoin (StdSphere)
open CompactWedgeFiniteFactor (FamilyWedge basePoints base point)
open FiniteAttachmentQuotient (AttachedQuotient attachingSet)

variable {K B : PreAbstractSimplicialComplex V}

private theorem triangle_card (i : Triangle K B) : Fintype.card (FaceIndex V i.val) = 3 :=
  (Fintype.card_coe i.val).trans i.property.2.1

private theorem triangle_card_ge_two (i : Triangle K B) :
    2 ≤ Fintype.card (FaceIndex V i.val) := by rw [triangle_card]; decide

private instance (i : Triangle K B) : Nonempty (FaceIndex V i.val) :=
  Fintype.card_pos_iff.mp (by rw [triangle_card]; decide)

private def triangleSphereCoordinates (i : Triangle K B) : Sphere (FaceIndex V i.val) ≃ₜ
    StdSphere 2 :=
  (reindexSphere (stdIndex (triangle_card_ge_two i))).trans (by
    have h : Fintype.card (FaceIndex V i.val) - 1 = 2 := by rw [triangle_card]
    rw [h]
    exact Homeomorph.refl _)

/-- The basepoint is the image of the collapsed boundary in standard sphere coordinates. -/
def sphereBase (i : Triangle K B) : StdSphere 2 := triangleSphereCoordinates i south

private def triangleBoundarySphere (i : Triangle K B) :
    Quotient (faceBoundarySetoid i.val) ≃ₜ StdSphere 2 :=
  (ambientBoundaryHomeomorph i.val (triangle_card_ge_two i)).trans (triangleSphereCoordinates i)

/-- A chart point evaluated in the corresponding sphere, including on the boundary. -/
def sphereChart (i : Triangle K B) : C(AmbientFace i.val, StdSphere 2) :=
  ⟨fun x => triangleBoundarySphere i (Quotient.mk _ x),
    (triangleBoundarySphere i).continuous.comp continuous_quotient_mk'⟩

private theorem sphereChart_eq_iff (i : Triangle K B) (x y : AmbientFace i.val) :
    sphereChart i x = sphereChart i y ↔ x = y ∨ (faceBoundary i.val x ∧ faceBoundary i.val y) :=
  (triangleBoundarySphere i).injective.eq_iff.trans Quotient.eq

private theorem sphereChart_base_iff (i : Triangle K B) (x : AmbientFace i.val) :
    sphereChart i x = sphereBase i ↔ faceBoundary i.val x := by
  change triangleSphereCoordinates i (psi ((faceCoordinateHomeomorph i.val).symm x)) =
    triangleSphereCoordinates i south ↔ _
  rw [(triangleSphereCoordinates i).injective.eq_iff, psi_south_iff]
  simpa only [(faceCoordinateHomeomorph i.val).apply_symm_apply] using
    (faceCoordinateHomeomorph_boundary i.val ((faceCoordinateHomeomorph i.val).symm x)).symm

private theorem sphereChart_surjective (i : Triangle K B) : Function.Surjective (sphereChart i) :=
  (triangleBoundarySphere i).surjective.comp Quotient.mk_surjective

private def sphereSum (K B : PreAbstractSimplicialComplex V) :
    C(Unit ⊕ Σ i : Triangle K B, AmbientFace i.val,
      Unit ⊕ Σ _ : Triangle K B, StdSphere 2) :=
  ⟨Sum.elim Sum.inl (fun a => Sum.inr ⟨a.1, sphereChart a.1 a.2⟩),
    continuous_inl.sumElim
      (continuous_sigma fun i => continuous_inr.comp
        (continuous_sigmaMk.comp (sphereChart i).continuous))⟩

private theorem sphereSum_core_iff (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B)
    (a : Unit ⊕ Σ i : Triangle K B, AmbientFace i.val) :
    sphereSum K B a ∈ basePoints (sphereBase (K := K) (B := B)) ↔
      a ∈ attachingSet (triangleChart (K := K) (B := B)) (core K B) := by
  rcases a with ⟨⟩ | ⟨i, x⟩
  · simp [sphereSum, basePoints, attachingSet]
  · let z : Σ _ : Triangle K B, StdSphere 2 := ⟨i, sphereChart i x⟩
    change (Sum.inr z = Sum.inl () ∨
        ∃ j : Triangle K B, Sum.inr z = Sum.inr ⟨j, sphereBase j⟩) ↔
      triangleChart i x ∈ core K B
    rw [triangle_core_iff hLow i x, ← sphereChart_base_iff]
    constructor
    · rintro (h | ⟨j, h⟩)
      · cases h
      · have he := Sum.inr.inj h
        have hj : i = j := congrArg Sigma.fst he
        subst j
        exact congrArg (fun z : Σ _ : Triangle K B, StdSphere 2 => z.2) he
    · intro h
      exact Or.inr ⟨i, by dsimp [z]; rw [h]⟩

private theorem sphereSum_relation (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B)
    (a b : Unit ⊕ Σ i : Triangle K B, AmbientFace i.val) :
    (subsetSetoid (attachingSet (triangleChart (K := K) (B := B)) (core K B))).r a b ↔
      (subsetSetoid (basePoints sphereBase)).r (sphereSum K B a) (sphereSum K B b) := by
  change (a = b ∨ (_ ∧ _)) ↔ (sphereSum K B a = sphereSum K B b ∨ (_ ∧ _))
  rw [sphereSum_core_iff hLow a, sphereSum_core_iff hLow b]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (h | h)
    · rcases a with ⟨⟩ | ⟨i, x⟩ <;> rcases b with ⟨⟩ | ⟨j, y⟩
      · exact Or.inl rfl
      · cases h
      · cases h
      · change (Sum.inr ⟨i, sphereChart i x⟩ : Unit ⊕ Σ _ : Triangle K B, StdSphere 2) =
          Sum.inr ⟨j, sphereChart j y⟩ at h
        have he := Sum.inr.inj h
        have hj : i = j := congrArg Sigma.fst he
        subst j
        have hCharts := congrArg (fun z : Σ _ : Triangle K B, StdSphere 2 => z.2) he
        rcases (sphereChart_eq_iff i x y).mp hCharts with hxy | ⟨hx, hy⟩
        · exact Or.inl (hxy ▸ rfl)
        · exact Or.inr ⟨(triangle_core_iff hLow i x).mpr hx, (triangle_core_iff hLow i y).mpr hy⟩
    · exact Or.inr h

private def attachedHomeomorphWedge (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B) :
    AttachedQuotient (triangleChart (K := K) (B := B)) (core K B) ≃ₜ
      FamilyWedge (sphereBase (K := K) (B := B)) := by
  letI (i : Triangle K B) : CompactSpace (AmbientFace i.val) :=
    isCompact_iff_compactSpace.mp (triangle_compact i.val)
  have hsurj : Function.Surjective (sphereSum K B) := by
    rintro (u | ⟨i, y⟩)
    · exact ⟨Sum.inl u, rfl⟩
    · obtain ⟨x, rfl⟩ := sphereChart_surjective i y
      exact ⟨Sum.inr ⟨i, x⟩, rfl⟩
  let g := (collapseMap (basePoints (sphereBase (K := K) (B := B)))).comp (sphereSum K B)
  have hg : IsQuotientMap g := isQuotientMap_quotient_mk'.comp
    ((sphereSum K B).continuous.isClosedMap.isQuotientMap (sphereSum K B).continuous hsurj)
  have hrel (a b : Unit ⊕ Σ i : Triangle K B, AmbientFace i.val) :
      (subsetSetoid (attachingSet (triangleChart (K := K) (B := B)) (core K B))).r a b ↔
        g a = g b :=
    (sphereSum_relation hLow a b).trans Quotient.eq.symm
  exact (Homeomorph.Quotient.congrRight hrel).trans (IsQuotientMap.homeomorph (f := g) hg)

/-- Evaluation of the presentation on the collapsed core and on the original triangle charts. -/
structure EvaluatesOnCharts
    (e : Collapse (core K B) ≃ₜ FamilyWedge (sphereBase (K := K) (B := B))) : Prop where
  apply_core (x : Space (twoSkeleton K)) (hx : x ∈ core K B) :
    e (collapseMap (core K B) x) = base sphereBase
  apply_triangle (i : Triangle K B) (x : AmbientFace i.val) :
    e (collapseMap (core K B) (triangleChart i x)) = point sphereBase i (sphereChart i x)

/-- The collapse of the two-skeleton along the subcomplex is the finite wedge of standard
two-spheres indexed by surviving triangles. -/
theorem exists_homeomorph (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B)
    (hVertex : ∃ v : V, ({v} : Finset V) ∈ K) :
    ∃ e : Collapse (core K B) ≃ₜ FamilyWedge (sphereBase (K := K) (B := B)),
      EvaluatesOnCharts e := by
  obtain ⟨v, hv⟩ := hVertex
  have hv2 : ({v} : Finset V).card ≤ 2 := by simp
  let x := FiniteVertexCylinder.vertexPoint (twoSkeleton K) v ⟨hv, hv2.trans (by decide)⟩
  have hx : x ∈ core K B :=
    (FiniteVertexCylinder.vertexPoint B v (hLow _ hv hv2)).property
  let x₀ : core K B := ⟨x, hx⟩
  let := realizationCompactSpace (twoSkeleton K)
  let : ∀ i : Triangle K B, CompactSpace (AmbientFace i.val) := fun i =>
    isCompact_iff_compactSpace.mp (triangle_compact i.val)
  obtain ⟨a, haBase, haChart⟩ := FiniteAttachmentQuotient.exists_homeomorph
    triangleChart x₀ (core_closed K B) (triangle_cover hLow)
    (fun _ _ _ h => Subtype.ext (congrArg (fun y : Space (twoSkeleton K) => y.val) h))
    (fun {_ _} => triangle_overlap hLow)
  let b := attachedHomeomorphWedge hLow
  refine ⟨a.symm.trans b, ⟨?_, ?_⟩⟩
  · intro y hy
    have he : collapseMap (core K B) y = collapseMap (core K B) x :=
      Quotient.sound (Or.inr ⟨hy, hx⟩)
    change b (a.symm (collapseMap (core K B) y)) = _
    rw [he, ← haBase, a.symm_apply_apply]
    rfl
  · intro i y
    change b (a.symm (collapseMap (core K B) (triangleChart i y))) = _
    rw [← haChart i y, a.symm_apply_apply]
    rfl

/-- A vertex is exactly the condition under which the collapsed space has the wedge
presentation. Without a vertex, the source quotient is empty and the wedge has its basepoint. -/
theorem exists_homeomorph_iff (hLow : ∀ s ∈ K, s.card ≤ 2 → s ∈ B) :
    (∃ e : Collapse (core K B) ≃ₜ FamilyWedge (sphereBase (K := K) (B := B)),
      EvaluatesOnCharts e) ↔ ∃ v : V, ({v} : Finset V) ∈ K := by
  refine ⟨?_, exists_homeomorph hLow⟩
  rintro ⟨e, _⟩
  obtain ⟨x, _⟩ := Quotient.mk_surjective (e.symm (base sphereBase))
  obtain ⟨s, hs, _⟩ := (realization_mem_iff (twoSkeleton K) x.val).1 x.property
  have hsK : s ∈ K := hs.1
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hsK).1
  exact ⟨v, (K.isRelLowerSet_faces hsK).2 (Finset.singleton_subset_iff.mpr hv) (by simp)⟩

#print axioms exists_homeomorph
#print axioms exists_homeomorph_iff

end D5.S3.Geometry.FiniteTwoSkeletonQuotient
