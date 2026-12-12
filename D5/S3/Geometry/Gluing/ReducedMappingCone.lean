/- GID: D5/S3/Geometry/Gluing/ReducedMappingCone
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/ReducedMappingCone
   mirror-E: none(waiver:reduced-mapping-cone)
   anchors: [mathlib/module/Mathlib.Topology.CompactOpen]
   utility: none
   digest: The reduced mapping cone of an ordinary wedge uses one cylinder on the entire wedge. -/

import D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy
import D5.S3.Geometry.Gluing.CubeSphereWedge

/-! A single reduced cylinder on an ordinary wedge and its coned-cell realization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.Gluing.ReducedMappingCone

open FiniteAttachmentHomotopy
open FiniteConeCollapse
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteConeUnionWedge (Collapse collapseMap subsetSetoid)
open CompactWedgeFiniteFactor (FamilyWedge point point_base)
open SingletonRetractionBasedInverse (BasedEquivalence)

universe u

section Cylinder

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private inductive Glue (b : X) (f : C(X, Y)) : Y ⊕ (I × X) → Y ⊕ (I × X) → Prop
  | top (x : X) : Glue b f (.inr (1, x)) (.inl (f x))
  | tip (x : X) : Glue b f (.inr (0, x)) (.inl (f b))
  | spine (t : I) : Glue b f (.inr (t, b)) (.inl (f b))

/-- Attach the height-one end of a single cylinder and collapse the height-zero
end and the marked vertical interval to the image of the marked point. -/
abbrev ReducedCylinder (b : X) (f : C(X, Y)) :=
  Quotient (Relation.EqvGen.setoid (Glue b f))

variable (b : X) (f : C(X, Y))

/-- The target inclusion in the reduced cylinder. -/
def target : C(Y, ReducedCylinder b f) :=
  ⟨fun y => Quotient.mk _ (.inl y), continuous_quotient_mk'.comp continuous_inl⟩

/-- The cylinder representative in the reduced quotient. -/
def cylinder : C(I × X, ReducedCylinder b f) :=
  ⟨fun p => Quotient.mk _ (.inr p), continuous_quotient_mk'.comp continuous_inr⟩

private theorem cylinder_top (x : X) : cylinder b f (1, x) = target b f (f x) :=
  Quotient.sound (.rel _ _ (.top x))

private theorem cylinder_tip (x : X) : cylinder b f (0, x) = target b f (f b) :=
  Quotient.sound (.rel _ _ (.tip x))

private theorem cylinder_spine (t : I) : cylinder b f (t, b) = target b f (f b) :=
  Quotient.sound (.rel _ _ (.spine t))

private def cylinderLift (g : C(Y, Z)) (k : C(I × X, Z))
    (top : ∀ x, k (1, x) = g (f x)) (tip : ∀ x, k (0, x) = g (f b))
    (spine : ∀ t, k (t, b) = g (f b)) : C(ReducedCylinder b f, Z) := by
  let raw : Y ⊕ (I × X) → Z := Sum.elim g k
  have respects (x y) (h : Relation.EqvGen (Glue b f) x y) : raw x = raw y := by
    induction h with
    | rel x y h =>
      cases h with
      | top x => exact top x
      | tip x => exact tip x
      | spine t => exact spine t
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact ⟨Quotient.lift raw respects, (g.continuous.sumElim k.continuous).quotient_lift respects⟩

private theorem cylinder_ext {g k : C(ReducedCylinder b f, Z)}
    (hy : ∀ y, g (target b f y) = k (target b f y))
    (hc : ∀ p, g (cylinder b f p) = k (cylinder b f p)) : g = k := by
  ext p
  induction p using Quotient.inductionOn with
  | h p =>
    cases p with
    | inl y => exact hy y
    | inr p => exact hc p

end Cylinder

section Radial

variable {J : Type u} {W : J → Type u} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {Y : Type u} [TopologicalSpace Y]
variable (L : ∀ i, PreAbstractSimplicialComplex (W i)) (v : ∀ i, W i)
variable (hv : ∀ i, ({v i} : Finset (W i)) ∈ L i)

private abbrev marks := fun i => vertexAt (L i) (v i) (hv i)

variable (f : C(FamilyWedge (marks L v hv), Y))

private abbrev wedgeBase := CompactWedgeFiniteFactor.base (marks L v hv)

private abbrev boundaryι :=
  simplicialInclusion (fun i => radialCell (L i)) (fun i => radialBoundary (L i))

private abbrev attaching := radialAttaching L v hv f

private abbrev radialAttachment := Attachment (boundaryι L) (attaching L v hv f)

private abbrev radialTarget : C(Y, radialAttachment L v hv f) :=
  (pushout.inl (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev radialCellInclusion :
    C((Σ i, Space (radialCell (L i))), radialAttachment L v hv f) :=
  (pushout.inr (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev spokes :=
  spokeSet (fun i => radialCell (L i)) (fun i => radialBoundary (L i))
    (fun i => radialSpoke (v i)) (attaching L v hv f) (f (wedgeBase L v hv))

private abbrev radialQuotient : C(radialAttachment L v hv f, RadialReducedCone L v hv f) :=
  collapseMap (spokes L v hv f)

private abbrev radialBase : RadialReducedCone L v hv f :=
  radialQuotient L v hv f (radialTarget L v hv f (f (wedgeBase L v hv)))

private abbrev chart (i : J) := (markedRadialConeHomeomorph (L i) (hv i)).val

private def radialPath (i : J) : C(I × Space (L i), RadialReducedCone L v hv f) :=
  (radialQuotient L v hv f).comp ((radialCellInclusion L v hv f).comp
    ((ContinuousMap.sigmaMk i).comp
      ((⟨chart L v hv i, (chart L v hv i).continuous⟩ : C(_, _)).comp (collapseMap _))))

private theorem radial_glue (a : Σ i, Subspace (radialCell (L i)) (radialBoundary (L i))) :
    radialTarget L v hv f (attaching L v hv f a) =
      radialCellInclusion L v hv f (boundaryι L a) :=
  congrArg (fun k : TopCat.of _ ⟶ radialAttachment L v hv f => k a) pushout.condition

private theorem radialPath_top (i : J) (x : Space (L i)) :
    radialPath L v hv f i (1, x) =
      radialQuotient L v hv f (radialTarget L v hv f (f (point _ i x))) := by
  change radialQuotient L v hv f (radialCellInclusion L v hv f
    ⟨i, chart L v hv i (collapseMap _ (1, x))⟩) = _
  rw [(markedRadialConeHomeomorph (L i) (hv i)).property.1]
  exact congrArg (radialQuotient L v hv f)
    (radial_glue L v hv f ⟨i, radialBoundaryInclusion (L i) x⟩).symm

private theorem radialPath_spine (i : J) (t : I) :
    radialPath L v hv f i (t, marks L v hv i) = radialBase L v hv f := by
  let x := chart L v hv i (collapseMap _ (t, marks L v hv i))
  have hx := ((markedRadialConeHomeomorph (L i) (hv i)).property.2 x).mp ⟨t, rfl⟩
  exact Quotient.sound (Or.inr ⟨Or.inr ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩, Or.inl rfl⟩)

private theorem radialPath_tip (i : J) (x : Space (L i)) :
    radialPath L v hv f i (0, x) = radialBase L v hv f := by
  have h : collapseMap {p : I × Space (L i) | p.1 = 0} (0, x) =
      collapseMap _ (0, marks L v hv i) := Quotient.sound (Or.inr ⟨rfl, rfl⟩)
  exact (congrArg (fun z => radialQuotient L v hv f
    (radialCellInclusion L v hv f ⟨i, chart L v hv i z⟩)) h).trans
    (radialPath_spine L v hv f i 0)

private def wedgePath : C(I × FamilyWedge (marks L v hv), RadialReducedCone L v hv f) :=
  (CubeSphereWedge.descendWedge (marks L v hv)
    (fun i => ((radialPath L v hv f i).comp ContinuousMap.prodSwap).curry)
    (x := ContinuousMap.const I (radialBase L v hv f)) (by
      intro i
      ext t
      exact radialPath_spine L v hv f i t)).uncurry.comp ContinuousMap.prodSwap

private theorem wedgePath_top (x : FamilyWedge (marks L v hv)) :
    wedgePath L v hv f (1, x) =
      radialQuotient L v hv f (radialTarget L v hv f (f x)) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with u | ⟨i, x⟩
    · cases u
      rfl
    · exact radialPath_top L v hv f i x

private def toRadial : C(ReducedCylinder (wedgeBase L v hv) f, RadialReducedCone L v hv f) :=
  cylinderLift _ f ((radialQuotient L v hv f).comp (radialTarget L v hv f))
    (wedgePath L v hv f) (wedgePath_top L v hv f) (by
      intro x
      induction x using Quotient.inductionOn with
      | h x =>
        rcases x with u | ⟨i, x⟩
        · cases u
          rfl
        · exact radialPath_tip L v hv f i x) (fun _ => rfl)

end Radial

end D5.S3.Geometry.Gluing.ReducedMappingCone
