/- GID: D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: Simultaneous face compression and row straightening in the tetrahedron boundary chart. -/
import D5.S3.Geometry.Gluing.OrientedTetrahedronBoundaryChart

/-! The based pinch of the ordered tetrahedron boundary compresses each face into a rectangle.
A boundary-relative homotopy straightens the three outer faces in their half-fan coordinates. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.OrientedTetrahedronBoundary

open FiniteSimplexBoundarySphere (Simplex minCoord minCoord_le minCoord_attained
  continuous_minCoord FaceIndex faceCoordinateHomeomorph)
open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary mem_boundary)
open FiniteSubcomplexCylinder (Subspace)
open FiniteConeCollapse (realization_mem_iff)
open CubeSphereWedge (Sphere sphereBase sphereQuotient)
open OrientedTriangleChart (squareSimplex)
open TetrahedronFacePinch (facet facetChart orderedFaces facetOrder)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K B : PreAbstractSimplicialComplex V}

open CubeSphereWedge (loopClass postcomposeLoop quotientLoop descendLoop sphereHomotopyOfClass)
open CompactWedgeFiniteFactor (FamilyWedge point base)
open FiniteTwoSkeletonQuotient (core sphereBase EvaluatesOnCharts)
open FiniteConeUnionWedge (Collapse)

abbrev Target (K B : PreAbstractSimplicialComplex V) :=
  FamilyWedge (FiniteTwoSkeletonQuotient.sphereBase (K := K) (B := B))

/-- Pull the actual attaching map back along the positive square patch of the
whole-boundary chart. -/
def oppositeAttachment
    (e : Collapse (core K B) ≃ₜ Target K B)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) : C(I^(Fin 2), Target K B) :=
  ⟨fun u => e (FiniteThreeSkeletonQuotient.attaching K B
      ⟨i, chart i order (sphereQuotient (oppositePatch u))⟩),
    e.continuous.comp ((FiniteThreeSkeletonQuotient.attaching K B).continuous.comp
      (continuous_sigmaMk.comp ((chart i order).continuous.comp
        (sphereQuotient.continuous.comp oppositePatch.continuous))))⟩

/-- A boundary-relative comparison from the actual face patch in the whole
chart to its compressed positive reference disk. -/
def oppositeAttachmentHomotopy
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : I^(Fin 2)) (hab : ∀ j, a j < b j) :
    (oppositeAttachment e i order).HomotopyRel
      (CubeStripCompression.compressRectangle a b hab
        (TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0))).1
      (Cube.boundary (Fin 2)) := by
  let p := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0)
  have hp : p.1 = oppositeAttachment e i order := by
    ext u
    change p u = e (FiniteThreeSkeletonQuotient.attaching K B
      ⟨i, chart i order (sphereQuotient (oppositePatch u))⟩)
    rw [chart_oppositePatch]
    exact TetrahedronFacePinch.faceLoop_apply he i (orderedFaces i order) (order 0) u
  exact (CubeStripCompression.rectangleHomotopy a b hab p).cast hp rfl

abbrev FaceWedge (i : Tetrahedron K) := CubeSphereWedge.SphereWedge (FaceIndex V i.val)
abbrev faceBase (i : Tetrahedron K) : FaceWedge i :=
  base (fun _ => CubeSphereWedge.sphereBase)

private theorem pinch_chart_base (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    TetrahedronFacePinch.pinch i (orderedFaces i order) (chart i order CubeSphereWedge.sphereBase) =
      faceBase i := by
  let v := order 1
  have hne : (order 0).val ≠ v.val := fun h => by
    have he : (0 : Fin 4) = 1 := order.injective (Subtype.ext h)
    exact (by decide : (0 : Fin 4) ≠ 1) he
  have hv : (order 0).val ∈ facet i v := Finset.mem_erase.mpr ⟨hne, (order 0).2⟩
  have hw : ∃ w : V, w ∈ facet i v ∧ w ≠ (order 0).val :=
    ⟨(order 2).val, Finset.mem_erase.mpr
      ⟨fun h => (by decide : (2 : Fin 4) ≠ 1) (order.injective (Subtype.ext h)), (order 2).2⟩,
      fun h => (by decide : (2 : Fin 4) ≠ 0) (order.injective (Subtype.ext h))⟩
  let x : FiniteSimplexBoundarySphere.AmbientFace (facet i v) := ⟨Pi.single (order 0).val 1,
    by
      rw [FiniteConeCollapse.faceSimplex_eq_convexHull]
      exact subset_convexHull ℝ _ ⟨(order 0).val, hv, rfl⟩⟩
  have he : chart i order CubeSphereWedge.sphereBase = facetChart i v x :=
    Subtype.ext (Subtype.ext (chart_base i order))
  obtain ⟨z, hz⟩ := (OrientedTriangleChart.squareFace (orderedFaces i order v)).surjective x
  have hzbd := (OrientedTriangleChart.squareFace_boundary (orderedFaces i order v) z).1 (by
    rw [hz]
    obtain ⟨w, hwv, hwo⟩ := hw
    refine ⟨w, hwv, ?_⟩
    change (Pi.single (order 0).val (1 : ℝ) : V → ℝ) w = 0
    rw [Pi.single_eq_of_ne hwo])
  rw [he, ← hz, TetrahedronFacePinch.pinch_apply_face]
  change point (fun _ => CubeSphereWedge.sphereBase) v (quotientLoop z) = _
  rw [GenLoop.boundary quotientLoop z hzbd]
  exact CompactWedgeFiniteFactor.point_base _ _

/-- The actual four-face pinch on the square quotient, based at vertex zero. -/
def chartedPinch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) :=
  postcomposeLoop ((TetrahedronFacePinch.pinch i (orderedFaces i order)).comp
    ⟨chart i order, (chart i order).continuous⟩) (pinch_chart_base i order) quotientLoop

private def faceLoopWedge (i : Tetrahedron K)
    (p : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase) :
    C(FaceWedge i, FaceWedge i) :=
  CubeSphereWedge.descendWedge (fun _ => CubeSphereWedge.sphereBase)
    (fun v => (point (fun _ => CubeSphereWedge.sphereBase) v).comp (descendLoop (p v)))
    (fun v => by
      rw [ContinuousMap.comp_apply, CubeSphereWedge.descendLoop_base]
      exact CompactWedgeFiniteFactor.point_base _ _)

private theorem faceLoopWedge_base (i : Tetrahedron K)
    (p : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase) :
    faceLoopWedge i p (faceBase i) = faceBase i := by
  simp [faceLoopWedge, faceBase]

private def faceLoopWedgeHomotopy (i : Tetrahedron K)
    (p q : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase)
    (H : ∀ v, (p v).1.HomotopyRel (q v).1 (Cube.boundary (Fin 2))) :
    (faceLoopWedge i p).HomotopyRel (faceLoopWedge i q) {faceBase i} := by
  apply CubeSphereWedge.descendWedgeHomotopy (fun _ => CubeSphereWedge.sphereBase)
    (x := faceBase i) (faceLoopWedge_base i p) (faceLoopWedge_base i q)
  intro v
  let Hp := sphereHomotopyOfClass (x := CubeSphereWedge.sphereBase)
    (CubeSphereWedge.descendLoop_base (p v)) (CubeSphereWedge.descendLoop_base (q v))
    (show loopClass (p v) = loopClass (q v) from Quotient.sound ⟨H v⟩)
  apply (Hp.compContinuousMap (point (fun _ => CubeSphereWedge.sphereBase) v)).cast
  · ext z
    rfl
  · ext z
    rfl

/-- Compress each face into an independently prescribed rectangle in its
original ordered square coordinates. -/
def compressedWedge (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    C(FaceWedge i, FaceWedge i) :=
  faceLoopWedge i (fun v => CubeStripCompression.compressRectangle (a v) (b v) (hab v) quotientLoop)

/-- The simultaneous face compression fixes the wedge basepoint throughout. -/
def compressedWedgeHomotopy (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    (ContinuousMap.id (FaceWedge i)).HomotopyRel (compressedWedge i a b hab) {faceBase i} := by
  have h : faceLoopWedge i (fun _ => quotientLoop) = ContinuousMap.id (FaceWedge i) := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (w | ⟨v, w⟩)
    · cases w
      rfl
    · exact Quotient.inductionOn w (fun _ => rfl)
  exact (faceLoopWedgeHomotopy i _ _ (fun v =>
    CubeStripCompression.rectangleHomotopy (a v) (b v) (hab v) quotientLoop)).cast h rfl

/-- On each physical face the compressed pinch evaluates the exact rectangle
map of that face's sphere summand. -/
theorem compressedPinch_apply_face (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (v : FaceIndex V i.val) (z : I^(Fin 2)) :
    compressedWedge i a b hab (TetrahedronFacePinch.pinch i (orderedFaces i order)
      (facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) z))) =
      point (fun _ => CubeSphereWedge.sphereBase) v
        (CubeStripCompression.compressRectangle (a v) (b v) (hab v) quotientLoop z) := by
  rw [TetrahedronFacePinch.pinch_apply_face]
  rfl

/-- The four-face pinch in the whole-boundary chart is homotopic to the
physical pinch with all four face maps explicitly compressed. -/
def chartedPinchCompression (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    (chartedPinch i order).1.HomotopyRel
      ((compressedWedge i a b hab).comp (chartedPinch i order).1) (Cube.boundary (Fin 2)) := by
  let H := compressedWedgeHomotopy i a b hab
  let p := chartedPinch i order
  exact
    { toFun := fun w => H (w.1, p w.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (p.1.continuous.comp continuous_snd))
      map_zero_left := fun z => H.apply_zero (p z)
      map_one_left := fun z => H.apply_one (p z)
      prop' := fun t z hz => H.eq_fst t (by rw [GenLoop.boundary p z hz]; exact Set.mem_singleton _) }

open CubeStripCompression (rowScaledRectangle rowScaledRectangleHomotopy
  triangularRowScale le_triangularRowScale rowScaledRectangle_apply_triangular)

/-- Rescale the transverse rows of each compressed face in its own ordered
square. The same wedge basepoint is used on all face boundaries. -/
def rowScaledWedge (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r) :
    C(FaceWedge i, FaceWedge i) :=
  faceLoopWedge i (fun v => rowScaledRectangle (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop)

/-- Simultaneously straighten the compressed face maps in their local fan
coordinates through a homotopy relative to the whole square boundary. -/
def chartedPinchRowHomotopy (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r) :
    ((compressedWedge i a b hab).comp (chartedPinch i order).1).HomotopyRel
      ((rowScaledWedge i a b hab scale hscale).comp (chartedPinch i order).1)
      (Cube.boundary (Fin 2)) := by
  let H := faceLoopWedgeHomotopy i _ _ (fun v =>
    rowScaledRectangleHomotopy (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop)
  let p := chartedPinch i order
  exact
    { toFun := fun w => H (w.1, p w.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (p.1.continuous.comp continuous_snd))
      map_zero_left := fun z => H.apply_zero (p z)
      map_one_left := fun z => H.apply_one (p z)
      prop' := fun t z hz => H.eq_fst t (by rw [GenLoop.boundary p z hz]; exact Set.mem_singleton _) }

/-- The endpoint of the simultaneous homotopy is an exact rectangle in each
outer half-fan's coordinates when the selected row scale is reciprocal. -/
theorem rowScaledPinch_apply_halfFan (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r)
    (j : Fin 3) (u : I^(Fin 2)) (a' b' : I^(Fin 2)) (hab' : ∀ k, a' k < b' k)
    (hc : 0 < (a (order j.succ) 0 : ℝ)) (hb : (b (order j.succ) 1 : ℝ) ≤ a (order j.succ) 0)
    (hs : scale (order j.succ) = triangularRowScale (a (order j.succ) 0) hc)
    (ha₀ : a' 0 = a (order j.succ) 0) (hb₀ : b' 0 = b (order j.succ) 0)
    (ha₁ : (a (order j.succ) 1 : ℝ) = (a (order j.succ) 0 : ℝ) * (a' 1 : ℝ))
    (hb₁ : (b (order j.succ) 1 : ℝ) = (a (order j.succ) 0 : ℝ) * (b' 1 : ℝ)) :
    rowScaledWedge i a b hab scale hscale (chartedPinch i order (halfFanPatch j u)) =
      point (fun _ => CubeSphereWedge.sphereBase) (order j.succ)
        (CubeStripCompression.compressRectangle a' b' hab' quotientLoop u) := by
  change rowScaledWedge i a b hab scale hscale (TetrahedronFacePinch.pinch i (orderedFaces i order)
    (chart i order (sphereQuotient (halfFanPatch j u)))) = _
  rw [chart_halfFanPatch, TetrahedronFacePinch.pinch_apply_face]
  let v := order j.succ
  change point (fun _ => CubeSphereWedge.sphereBase) v
    (rowScaledRectangle (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop
      (halfFanReference u)) = _
  apply congrArg (point (fun _ => CubeSphereWedge.sphereBase) v)
  have compare (l : C(I, ℝ)) (hl : ∀ r, (b v 1 : ℝ) ≤ l r)
      (he : l = triangularRowScale (a v 0) hc) :
      rowScaledRectangle (a v) (b v) (hab v) l hl quotientLoop (halfFanReference u) =
        CubeStripCompression.compressRectangle a' b' hab' quotientLoop u := by
    subst l
    exact rowScaledRectangle_apply_triangular (a v) (b v) a' b' (hab v) hab' hc hb
      ha₀ hb₀ ha₁ hb₁ quotientLoop (halfFanReference u) u rfl rfl
  exact compare _ _ hs

def fraction (n d : ℕ) (h : n ≤ d) : I :=
  ⟨(n : ℝ) / d, div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

def patchLower : I^(Fin 2) := ![fraction 1 4 (by decide), fraction 1 16 (by decide)]
def patchUpper : I^(Fin 2) := ![fraction 1 2 (by decide), fraction 1 8 (by decide)]
def fanLower : I^(Fin 2) := fun _ => fraction 1 4 (by decide)
def fanUpper : I^(Fin 2) := fun _ => fraction 1 2 (by decide)

theorem patch_lt (k : Fin 2) : patchLower k < patchUpper k := by
  change (patchLower k : ℝ) < patchUpper k
  fin_cases k <;> norm_num [patchLower, patchUpper, fraction]

theorem fan_lt (k : Fin 2) : fanLower k < fanUpper k := by
  change (fanLower k : ℝ) < fanUpper k
  norm_num [fanLower, fanUpper, fraction]

private theorem patchLower_pos : 0 < (patchLower 0 : ℝ) := by
  norm_num [patchLower, fraction]

private theorem patchUpper_le : (patchUpper 1 : ℝ) ≤ patchLower 0 := by
  norm_num [patchUpper, patchLower, fraction]

private def patchScale (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) : C(I, ℝ) :=
  if v = order 0 then ContinuousMap.const _ 1 else triangularRowScale (patchLower 0) patchLower_pos

private theorem patchScale_le (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) (r : I) : (patchUpper 1 : ℝ) ≤ patchScale i order v r := by
  by_cases h : v = order 0
  · simpa [patchScale, h] using (patchUpper 1).2.2
  · simp only [patchScale, ite_eq_right h]
    exact patchUpper_le.trans (le_triangularRowScale _ patchLower_pos r)

/-- A single representative with the three outer face maps straightened in
their half-fan squares and with ordinary compression on the opposite face. -/
def straightenedPinch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) := by
  refine postcomposeLoop (rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper)
    (fun _ => patch_lt) (patchScale i order) (patchScale_le i order)) ?_ (chartedPinch i order)
  exact faceLoopWedge_base i _

/-- The explicit half-fan representative has the boundary-relative class of
the original charted pinch. -/
theorem straightenedPinch_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (chartedPinch i order) = loopClass (straightenedPinch i order) := by
  apply Quotient.sound
  exact ⟨(chartedPinchCompression i order _ _ (fun _ => patch_lt)).trans
    (chartedPinchRowHomotopy i order _ _ (fun _ => patch_lt)
      (patchScale i order) (patchScale_le i order))⟩

/-- In every outer half-fan the single straightened map is the reference
quotient loop compressed to the concrete rectangle `[1/4, 1/2]²`. -/
theorem straightenedPinch_apply_halfFan (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) (u : I^(Fin 2)) :
    straightenedPinch i order (halfFanPatch j u) =
      point (fun _ => CubeSphereWedge.sphereBase) (order j.succ)
        (CubeStripCompression.compressRectangle fanLower fanUpper fan_lt quotientLoop u) := by
  apply rowScaledPinch_apply_halfFan i order _ _ (fun _ => patch_lt) (patchScale i order)
    (patchScale_le i order) j u _ _ fan_lt patchLower_pos patchUpper_le
  · simp [patchScale, Fin.succ_ne_zero]
  · rfl
  · rfl
  · norm_num [patchLower, fanLower, fraction]
  · norm_num [patchUpper, patchLower, fanUpper, fraction]

/-- On the positive opposite patch the same representative still reads the
original ordered face in its compressed reference rectangle. -/
theorem straightenedPinch_apply_opposite (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (u : I^(Fin 2)) :
    straightenedPinch i order (oppositePatch u) =
      point (fun _ => CubeSphereWedge.sphereBase) (order 0)
        (CubeStripCompression.compressRectangle patchLower patchUpper patch_lt quotientLoop u) := by
  change rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper) (fun _ => patch_lt)
    (patchScale i order) (patchScale_le i order) (TetrahedronFacePinch.pinch i (orderedFaces i order)
      (chart i order (sphereQuotient (oppositePatch u)))) = _
  rw [chart_oppositePatch, TetrahedronFacePinch.pinch_apply_face]
  change point (fun _ => CubeSphereWedge.sphereBase) (order 0)
    (rowScaledRectangle patchLower patchUpper patch_lt (patchScale i order (order 0))
      (patchScale_le i order (order 0)) quotientLoop u) = _
  apply congrArg (point (fun _ => CubeSphereWedge.sphereBase) (order 0))
  have he : patchScale i order (order 0) = ContinuousMap.const _ 1 := by simp [patchScale]
  have compare (l : C(I, ℝ)) (hl : ∀ r, (patchUpper 1 : ℝ) ≤ l r)
      (h : l = ContinuousMap.const _ 1) :
      rowScaledRectangle patchLower patchUpper patch_lt l hl quotientLoop u =
        CubeStripCompression.compressRectangle patchLower patchUpper patch_lt quotientLoop u := by
    subst l
    exact CubeStripCompression.rowScaledRectangle_one _ _ _ _ _ _
  exact compare _ _ he

/-- The straightened loop after retaining the surviving physical faces. -/
def straightenedAttachment (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  postcomposeLoop (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (by simp [TetrahedronFacePinch.toTriangleWedge, faceBase]) (straightenedPinch i order)

/-- The original attaching map in the boundary chart is homotopic relative
to the square rim to the representative with the three outer rows straightened. -/
def attachmentStraightening
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    (ContinuousMap.comp ⟨e, e.continuous⟩
      ((FiniteThreeSkeletonQuotient.attaching K B).comp
        ⟨fun u => ⟨i, chart i order (sphereQuotient u)⟩,
          continuous_sigmaMk.comp ((chart i order).continuous.comp sphereQuotient.continuous)⟩)).HomotopyRel (straightenedAttachment (B := B) i order).1 (Cube.boundary (Fin 2)) := by
  let f := TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
  let H := (chartedPinchCompression i order _ _ (fun _ => patch_lt)).trans
    (chartedPinchRowHomotopy i order _ _ (fun _ => patch_lt)
      (patchScale i order) (patchScale_le i order))
  apply (H.compContinuousMap f).cast
  · ext u
    exact (TetrahedronFacePinch.attaching_eq_pinch he i (orderedFaces i order)
      (chart i order (sphereQuotient u))).symm
  · rfl

private theorem straightenedPinch_apply_face (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (v : FaceIndex V i.val) (z u : I^(Fin 2))
    (h : chart i order (sphereQuotient z) =
      facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) u)) :
    straightenedPinch i order z =
      point (fun _ => CubeSphereWedge.sphereBase) v
        (rowScaledRectangle patchLower patchUpper patch_lt (patchScale i order v)
          (patchScale_le i order v) quotientLoop u) := by
  change rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper) (fun _ => patch_lt)
    (patchScale i order) (patchScale_le i order) (TetrahedronFacePinch.pinch i
      (orderedFaces i order) (chart i order (sphereQuotient z))) = _
  rw [h, TetrahedronFacePinch.pinch_apply_face]
  rfl

private theorem chart_face_exists (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (z : I^(Fin 2)) : ∃ v u, chart i order (sphereQuotient z) =
      facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) u) := by
  let p := chart i order (sphereQuotient z)
  obtain ⟨s, hs, hp⟩ := (realization_mem_iff _ _).mp p.property
  have hproper := ((mem_boundary i s).mp hs).1
  obtain ⟨v, hvi, hvs⟩ := Finset.exists_of_ssubset hproper
  let w : FaceIndex V i.val := ⟨v, hvi⟩
  let q : FiniteSimplexBoundarySphere.AmbientFace (facet i w) :=
    ⟨p.val.val, hp.1, hp.2.1, fun k hk => hp.2.2 k (fun h =>
      hk (Finset.mem_erase.mpr ⟨fun he => hvs (by simpa only [he] using h),
        hproper.subset h⟩))⟩
  obtain ⟨u, hu⟩ := (OrientedTriangleChart.squareFace (orderedFaces i order w)).surjective q
  refine ⟨w, u, ?_⟩
  rw [hu]
  exact Subtype.ext (Subtype.ext rfl)

private theorem eq_of_chart_eq_of_ne_base (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) {z w : I^(Fin 2)}
    (hz : straightenedPinch i order z ≠ faceBase i)
    (h : chart i order (sphereQuotient z) = chart i order (sphereQuotient w)) : z = w := by
  rcases (squareBoundaryMap_fibers i order z w).1 h with he | ⟨he, _⟩
  · exact he
  · exact (hz (GenLoop.boundary _ _ he)).elim

theorem mem_opposite_or_halfFan (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (z : I^(Fin 2))
    (hz : straightenedPinch i order z ≠ faceBase i) :
    (∃ u, z = oppositePatch u ∧ (∀ k, patchLower k < u k ∧ u k < patchUpper k)) ∨
      ∃ j u, z = halfFanPatch j u ∧ (∀ k, fanLower k < u k ∧ u k < fanUpper k) := by
  obtain ⟨v, w, hw⟩ := chart_face_exists i order z
  obtain ⟨k, rfl⟩ := order.surjective v
  have he := straightenedPinch_apply_face i order _ z w hw
  have hs := CubeStripCompression.rowScaledRectangle_of_ne_base _ _ patch_lt
    (patchScale i order (order k)) (patchScale_le i order _) quotientLoop w (by
      intro h
      apply hz
      rw [he, h, CompactWedgeFiniteFactor.point_base])
  revert hw hs
  refine Fin.cases ?_ (fun j => ?_) k
  · intro hw hs
    have hscale : patchScale i order (order 0) (w 0) = 1 := by simp [patchScale]
    rw [hscale, one_mul] at hs
    exact Or.inl ⟨w, eq_of_chart_eq_of_ne_base i order hz
      (hw.trans (chart_oppositePatch i order w).symm), fun a => by
        fin_cases a
        · exact ⟨hs.1, hs.2.1⟩
        · exact hs.2.2⟩
  · intro hw hs
    have ha : (patchLower 0 : ℝ) = 1 / 4 := by norm_num [patchLower, fraction]
    have hr : (1 / 4 : ℝ) < w 0 := by rw [← ha]; exact hs.1
    have hscale : patchScale i order (order j.succ) (w 0) = (1 / 4 : ℝ) / w 0 := by
      simp only [patchScale, order.injective.eq_iff, Fin.succ_ne_zero, ite_false]
      change (patchLower 0 : ℝ) / max (patchLower 0 : ℝ) (w 0 : ℝ) = _
      rw [ha, max_eq_right hr.le]
    rw [hscale] at hs
    let r : ℝ := w 0
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hl : (1 / 4 : ℝ) < (w 1 : ℝ) / r := by
      have h := hs.2.2.1
      norm_num [patchLower, fraction] at h
      change (1 / 16 : ℝ) < (1 / 4) / r * (w 1 : ℝ) at h
      have hf : (1 / 4 : ℝ) / r * w 1 = (1 / 4 : ℝ) * ((w 1 : ℝ) / r) := by ring
      rw [hf] at h
      linarith
    have hh : (w 1 : ℝ) / r < (1 / 2 : ℝ) := by
      have h := hs.2.2.2
      norm_num [patchUpper, fraction] at h
      change (1 / 4 : ℝ) / r * (w 1 : ℝ) < 1 / 8 at h
      have hf : (1 / 4 : ℝ) / r * w 1 = (1 / 4 : ℝ) * ((w 1 : ℝ) / r) := by ring
      rw [hf] at h
      linarith
    let u : I^(Fin 2) := ![w 0, ⟨(w 1 : ℝ) / r, by linarith, by linarith⟩]
    have hu : halfFanReference u = w := by
      funext a
      apply Subtype.ext
      fin_cases a
      · rfl
      · change r * ((w 1 : ℝ) / r) = _
        exact mul_div_cancel₀ _ hrpos.ne'
    refine Or.inr ⟨j, u, eq_of_chart_eq_of_ne_base i order hz ?_, ?_⟩
    · rw [chart_halfFanPatch, hu]
      exact hw
    · intro a
      fin_cases a
      · exact ⟨hs.1, hs.2.1⟩
      · constructor
        · change (fanLower 1 : ℝ) < (w 1 : ℝ) / r
          simpa [fanLower, fraction] using hl
        · change (w 1 : ℝ) / r < (fanUpper 1 : ℝ)
          simpa [fanUpper, fraction] using hh

#print axioms oppositeAttachmentHomotopy
#print axioms chartedPinchCompression
#print axioms compressedPinch_apply_face
#print axioms chartedPinchRowHomotopy
#print axioms rowScaledPinch_apply_halfFan
#print axioms straightenedPinch_class
#print axioms straightenedPinch_apply_halfFan
#print axioms straightenedPinch_apply_opposite
#print axioms attachmentStraightening

end D5.S3.Geometry.OrientedTetrahedronBoundary
