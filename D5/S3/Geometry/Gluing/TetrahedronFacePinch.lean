/- GID: D5/S3/Geometry/Gluing/TetrahedronFacePinch
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/TetrahedronFacePinch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: The actual tetrahedron attachment factors through the pinch of its four faces. -/
import D5.S3.Geometry.Gluing.OrientedTriangleChart
import D5.S3.Geometry.Gluing.FiniteThreeSkeletonQuotient

/-! Pinching the edges uses the finite cover by the original barycentric faces. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval ContinuousMap

namespace D5.S3.Geometry.TetrahedronFacePinch

open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary boundaryChart faceChart attaching
  mem_boundary wedge_attaching_triangle wedge_attaching_collapsed)
open FiniteTwoSkeletonQuotient (Triangle sphereBase EvaluatesOnCharts core)
open FiniteSimplexBoundarySphere (AmbientFace FaceIndex faceBoundary)
open FiniteConeCollapse (faceSimplex realization_mem_iff faceSimplex_eq_convexHull)
open FiniteConeUnionWedge (Collapse)
open FiniteSubcomplexCylinder (Subspace)
open CompactWedgeFiniteFactor (FamilyWedge base point)
open CubeSphereWedge (SphereWedge sphereQuotient)
open OrientedTriangleChart (squareFace squareFace_boundary squareSphere squareSphere_apply
  squareSphere_base)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K B : PreAbstractSimplicialComplex V}

/-- Each face keeps its original vertex labels and is indexed by the omitted vertex. -/
def facet (i : Tetrahedron K) (v : FaceIndex V i.val) : Finset V := i.val.erase v.val

private theorem facet_subset (i : Tetrahedron K) (v : FaceIndex V i.val) :
    facet i v ⊆ i.val := Finset.erase_subset _ _

private theorem facet_card (i : Tetrahedron K) (v : FaceIndex V i.val) :
    (facet i v).card = 3 := by
  rw [facet, Finset.card_erase_of_mem v.property, i.property.2]

private theorem facet_mem (i : Tetrahedron K) (v : FaceIndex V i.val) :
    facet i v ∈ K :=
  (K.isRelLowerSet_faces i.property.1).2 (facet_subset i v)
    (Finset.card_pos.mp (by rw [facet_card]; decide))

/-- The given order of a tetrahedron determines the face orders by deleting one vertex. -/
def facetOrder (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) :
    Fin 3 ≃ FaceIndex V (facet i (order k)) :=
  Equiv.ofBijective (fun j =>
    ⟨(order (k.succAbove j)).val, Finset.mem_erase.mpr
      ⟨fun h => Fin.succAbove_ne k j (order.injective (Subtype.ext h)),
        (order (k.succAbove j)).property⟩⟩) (by
    constructor
    · intro j l h
      have he : (order (k.succAbove j)).val = (order (k.succAbove l)).val :=
        congrArg (fun v : FaceIndex V (facet i (order k)) => v.val) h
      exact Fin.succAbove_right_injective (order.injective (Subtype.ext he))
    · intro v
      let w : FaceIndex V i.val := ⟨v.val, (facet_subset i _) v.property⟩
      have hne : order.symm w ≠ k := by
        intro h
        exact (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val
          ((order.apply_symm_apply w).symm.trans (congrArg order h)))
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      refine ⟨j, Subtype.ext ?_⟩
      change (order (k.succAbove j)).val = v.val
      rw [hj]
      exact congrArg Subtype.val (order.apply_symm_apply w))

/-- Include one closed face in the actual tetrahedron boundary. -/
def facetChart (i : Tetrahedron K) (v : FaceIndex V i.val) :
    C(AmbientFace (facet i v), Subspace (cell i) (boundary i)) :=
  faceChart i (facet_subset i v) (facet_card i v)

private def cover (i : Tetrahedron K) :
    C((Σ v : FaceIndex V i.val, AmbientFace (facet i v)), Subspace (cell i) (boundary i)) :=
  ContinuousMap.sigma (facetChart i)

private theorem cover_surjective (i : Tetrahedron K) : Function.Surjective (cover i) := by
  intro x
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff _ _).mp x.property
  have hproper := ((mem_boundary i s).mp hs).1
  obtain ⟨v, hvi, hvs⟩ := Finset.exists_of_ssubset hproper
  let w : FaceIndex V i.val := ⟨v, hvi⟩
  have hsub : s ⊆ facet i w := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hvs (by simpa only [h] using hu), hproper.subset hu⟩
  exact ⟨⟨w, ⟨x.val.val, hx.1, hx.2.1, fun u hu =>
    hx.2.2 u (fun h => hu (hsub h))⟩⟩, Subtype.ext (Subtype.ext rfl)⟩

private theorem cover_quotient (i : Tetrahedron K) : IsQuotientMap (cover i) := by
  let (v : FaceIndex V i.val) : CompactSpace (AmbientFace (facet i v)) :=
    isCompact_iff_compactSpace.mp (by
      rw [faceSimplex_eq_convexHull]
      exact ((facet i v).finite_toSet.image _).isCompact_convexHull ℝ)
  exact (cover i).continuous.isClosedMap.isQuotientMap (cover i).continuous (cover_surjective i)

private theorem cover_overlap (i : Tetrahedron K)
    {v w : FaceIndex V i.val} (hne : v ≠ w) {x : AmbientFace (facet i v)}
    {y : AmbientFace (facet i w)} (h : cover i ⟨v, x⟩ = cover i ⟨w, y⟩) :
    faceBoundary (facet i v) x ∧ faceBoundary (facet i w) y := by
  have he : x.val = y.val := congrArg (fun z => z.val.val) h
  have hvw : v.val ≠ w.val := fun eq => hne (Subtype.ext eq)
  constructor
  · exact ⟨w.val, Finset.mem_erase.mpr ⟨Ne.symm hvw, w.property⟩,
      he ▸ y.property.2.2 _ (Finset.notMem_erase _ _)⟩
  · exact ⟨v.val, Finset.mem_erase.mpr ⟨hvw, v.property⟩,
      he.symm ▸ x.property.2.2 _ (Finset.notMem_erase _ _)⟩

private def faceToCube (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) :
    C(AmbientFace (facet i v), SphereWedge (FaceIndex V i.val)) :=
  (point (fun _ => CubeSphereWedge.sphereBase) v).comp
    (sphereQuotient.comp ⟨_, (squareFace (order v)).symm.continuous⟩)

private theorem faceToCube_base (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) (x : AmbientFace (facet i v)) (hx : faceBoundary (facet i v) x) :
    faceToCube i order v x = base (fun _ => CubeSphereWedge.sphereBase) := by
  have h := (squareFace_boundary (order v) ((squareFace (order v)).symm x)).mp
    (by simpa only [Homeomorph.apply_symm_apply] using hx)
  change point (fun _ => CubeSphereWedge.sphereBase) v
    (sphereQuotient ((squareFace (order v)).symm x)) = _
  rw [show sphereQuotient _ = CubeSphereWedge.sphereBase from
    GenLoop.boundary CubeSphereWedge.quotientLoop _ h]
  exact CompactWedgeFiniteFactor.point_base _ _

private theorem faceToCube_compatible (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (a b : Σ v : FaceIndex V i.val, AmbientFace (facet i v))
    (h : cover i a = cover i b) :
    faceToCube i order a.1 a.2 = faceToCube i order b.1 b.2 := by
  obtain ⟨v, x⟩ := a
  obtain ⟨w, y⟩ := b
  by_cases hvw : v = w
  · subst w
    have he : x = y := Subtype.ext (congrArg (fun z => z.val.val) h)
    rw [he]
  · obtain ⟨hx, hy⟩ := cover_overlap i hvw h
    rw [faceToCube_base i order v x hx, faceToCube_base i order w y hy]

/-- Pinch the edges of the actual tetrahedron boundary and identify the four faces
with the corresponding square quotients. -/
def pinch (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v)) :
    C(Subspace (cell i) (boundary i), SphereWedge (FaceIndex V i.val)) := by
  let f := ContinuousMap.sigma (faceToCube i order)
  exact (cover_quotient i).lift f (fun a b h => faceToCube_compatible i order a b h)

/-- On the actual triangular chart the pinch is the inclusion of its own square quotient. -/
theorem pinch_apply_face (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) (z : I^(Fin 2)) :
    pinch i order (facetChart i v (squareFace (order v) z)) =
      point (fun _ => CubeSphereWedge.sphereBase) v (sphereQuotient z) := by
  have h := congrArg (fun f : C((Σ w : FaceIndex V i.val, AmbientFace (facet i w)),
    SphereWedge (FaceIndex V i.val)) => f ⟨v, squareFace (order v) z⟩)
    ((cover_quotient i).lift_comp (ContinuousMap.sigma (faceToCube i order))
      (fun a b h => faceToCube_compatible i order a b h))
  refine h.trans ?_
  change point (fun _ => CubeSphereWedge.sphereBase) v
    (sphereQuotient ((squareFace (order v)).symm (squareFace (order v) z))) = _
  rw [Homeomorph.symm_apply_apply]

private def survivingWedgeMap (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) :
    C(CubeSphereWedge.Sphere, FamilyWedge (sphereBase (K := K) (B := B))) := by
  classical
  exact if h : facet i v ∈ B then ContinuousMap.const _ (base sphereBase)
    else
      let t : Triangle K B := ⟨facet i v, facet_mem i v, facet_card i v, h⟩
      (point sphereBase t).comp ⟨_, (squareSphere t (order v)).continuous⟩

private theorem survivingWedgeMap_base (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) :
    survivingWedgeMap (B := B) i order v CubeSphereWedge.sphereBase = base sphereBase := by
  unfold survivingWedgeMap
  split
  · rfl
  · rename_i h
    let t : Triangle K B := ⟨facet i v, facet_mem i v, facet_card i v, h⟩
    change point sphereBase t (squareSphere t (order v) CubeSphereWedge.sphereBase) = _
    rw [squareSphere_base]
    exact CompactWedgeFiniteFactor.point_base _ _

/-- Retain surviving faces in their original sphere charts and send the other faces to the
common basepoint. -/
def toTriangleWedge (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v)) :
    C(SphereWedge (FaceIndex V i.val), FamilyWedge (sphereBase (K := K) (B := B))) :=
  CubeSphereWedge.descendWedge _ (survivingWedgeMap i order) (survivingWedgeMap_base i order)

/-- The actual tetrahedron attaching map, transported to the triangle wedge, is pointwise
equal to its four-face pinch followed by the surviving triangle charts. -/
theorem attaching_eq_pinch
    {e : Collapse (core K B) ≃ₜ FamilyWedge (sphereBase (K := K) (B := B))}
    (he : EvaluatesOnCharts e) (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (x : Subspace (cell i) (boundary i)) :
    e (attaching K B ⟨i, x⟩) = toTriangleWedge (B := B) i order (pinch i order x) := by
  obtain ⟨⟨v, p⟩, rfl⟩ := cover_surjective i x
  obtain ⟨z, rfl⟩ := (squareFace (order v)).surjective p
  change e (attaching K B ⟨i, facetChart i v (squareFace (order v) z)⟩) =
    toTriangleWedge (B := B) i order (pinch i order (facetChart i v (squareFace (order v) z)))
  rw [pinch_apply_face, toTriangleWedge, CubeSphereWedge.descendWedge_point]
  unfold survivingWedgeMap
  split
  · rename_i h
    exact wedge_attaching_collapsed he i (facet_subset i v) (facet_card i v) h _
  · rename_i h
    let t : Triangle K B := ⟨facet i v, facet_mem i v, facet_card i v, h⟩
    change _ = point sphereBase t (squareSphere t (order v) (sphereQuotient z))
    rw [squareSphere_apply]
    exact wedge_attaching_triangle he i t (facet_subset i v) _

open CubeSphereWedge (loopClass postcomposeLoop quotientLoop)
open CubeStripCompression (StripSubdivision stripSubdivision_class)

private abbrev Target (K B : PreAbstractSimplicialComplex V) :=
  FamilyWedge (sphereBase (K := K) (B := B))

/-- A face restriction of the actual attachment, expressed in its ordered square chart. -/
def faceLoop (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) : GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  postcomposeLoop (survivingWedgeMap i order v) (survivingWedgeMap_base i order v) quotientLoop

/-- The square loop evaluates the actual attaching map on the corresponding original face. -/
theorem faceLoop_apply
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e) (i : Tetrahedron K)
    (order : ∀ v : FaceIndex V i.val, Fin 3 ≃ FaceIndex V (facet i v))
    (v : FaceIndex V i.val) (z : I^(Fin 2)) :
    faceLoop (B := B) i order v z =
      e (attaching K B ⟨i, facetChart i v (squareFace (order v) z)⟩) := by
  rw [attaching_eq_pinch he i order, pinch_apply_face, toTriangleWedge,
    CubeSphereWedge.descendWedge_point]
  rfl

/-- Each face is ordered by deletion from the ordered tetrahedron. -/
def orderedFaces (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) : Fin 3 ≃ FaceIndex V (facet i v) :=
  (order.apply_symm_apply v) ▸ facetOrder i order (order.symm v)

/-- Place the actual face restrictions in four dyadic strips. Odd deletion indices
reflect coordinate zero, as in the alternating simplex boundary. -/
def fourFaceStrips (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : I^(Fin 2)) (hab : ∀ j, a j < b j) :
    StripSubdivision (Target K B) (base sphereBase) :=
  let patch (k : Fin 4) (reverse : Bool) :=
    StripSubdivision.patch a b hab reverse (faceLoop (B := B) i (orderedFaces i order) (order k))
  .split (.split (patch 0 false) (patch 1 true)) (.split (patch 2 false) (patch 3 true))

/-- The strip representative has the alternating product of the four exact face loops. -/
theorem fourFaceStrips_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : I^(Fin 2)) (hab : ∀ j, a j < b j) :
    loopClass (fourFaceStrips (B := B) i order a b hab).loop =
      loopClass (faceLoop (B := B) i (orderedFaces i order) (order 0)) *
      (loopClass (faceLoop (B := B) i (orderedFaces i order) (order 1)))⁻¹ *
      loopClass (faceLoop (B := B) i (orderedFaces i order) (order 2)) *
      (loopClass (faceLoop (B := B) i (orderedFaces i order) (order 3)))⁻¹ := by
  rw [stripSubdivision_class]
  simp [fourFaceStrips, StripSubdivision.factors, mul_assoc]

#print axioms squareSphere
#print axioms attaching_eq_pinch
#print axioms fourFaceStrips_class

end D5.S3.Geometry.TetrahedronFacePinch
