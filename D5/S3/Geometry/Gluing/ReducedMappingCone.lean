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
open scoped BigOperators ContinuousMap unitInterval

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

/-- The original target in the attachment of ordinary radial cells. -/
abbrev radialAttachmentTarget : C(Y, radialAttachment L v hv f) :=
  (pushout.inl (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev radialCellInclusion :
    C((Σ i, Space (radialCell (L i))), radialAttachment L v hv f) :=
  (pushout.inr (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev spokes :=
  spokeSet (fun i => radialCell (L i)) (fun i => radialBoundary (L i))
    (fun i => radialSpoke (v i)) (attaching L v hv f) (f (wedgeBase L v hv))

private abbrev radialQuotient : C(radialAttachment L v hv f, RadialReducedCone L v hv f) :=
  collapseMap (spokes L v hv f)

/-- The original target after the marked spokes have been collapsed. -/
abbrev radialReducedTarget : C(Y, RadialReducedCone L v hv f) :=
  (radialQuotient L v hv f).comp (radialAttachmentTarget L v hv f)

private abbrev radialBase : RadialReducedCone L v hv f :=
  radialReducedTarget L v hv f (f (wedgeBase L v hv))

private abbrev chart (i : J) := (markedRadialConeHomeomorph (L i) (hv i)).val

/-- The ordinary radial chart followed by the spoke quotient. -/
def radialPath (i : J) : C(I × Space (L i), RadialReducedCone L v hv f) :=
  (radialQuotient L v hv f).comp ((radialCellInclusion L v hv f).comp
    ((ContinuousMap.sigmaMk i).comp
      ((⟨chart L v hv i, (chart L v hv i).continuous⟩ : C(_, _)).comp (collapseMap _))))

private theorem radial_glue (a : Σ i, Subspace (radialCell (L i)) (radialBoundary (L i))) :
    radialAttachmentTarget L v hv f (attaching L v hv f a) =
      radialCellInclusion L v hv f (boundaryι L a) :=
  congrArg (fun k : TopCat.of _ ⟶ radialAttachment L v hv f => k a) pushout.condition

private theorem radialPath_top (i : J) (x : Space (L i)) :
    radialPath L v hv f i (1, x) =
      radialQuotient L v hv f (radialAttachmentTarget L v hv f (f (point _ i x))) := by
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
      radialQuotient L v hv f (radialAttachmentTarget L v hv f (f x)) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with u | ⟨i, x⟩
    · cases u
      rfl
    · exact radialPath_top L v hv f i x

private def toRadial : C(ReducedCylinder (wedgeBase L v hv) f, RadialReducedCone L v hv f) :=
  cylinderLift _ f ((radialQuotient L v hv f).comp (radialAttachmentTarget L v hv f))
    (wedgePath L v hv f) (wedgePath_top L v hv f) (by
      intro x
      induction x using Quotient.inductionOn with
      | h x =>
        rcases x with u | ⟨i, x⟩
        · cases u
          rfl
        · exact radialPath_tip L v hv f i x) (fun _ => rfl)

private abbrev singleCone := ReducedCylinder (wedgeBase L v hv) f

private def fromOrdinaryCone (i : J) :
    C(Collapse {p : I × Space (L i) | p.1 = 0}, singleCone L v hv f) := by
  let k := (cylinder (wedgeBase L v hv) f).comp
    ((ContinuousMap.id I).prodMap (point (marks L v hv) i))
  have hk (p q) (h : (subsetSetoid {p : I × Space (L i) | p.1 = 0}).r p q) :
      k p = k q := by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · change p.1 = 0 at hp
      change q.1 = 0 at hq
      change cylinder _ f (p.1, point _ i p.2) = cylinder _ f (q.1, point _ i q.2)
      rw [hp, hq, cylinder_tip, cylinder_tip]
  exact ⟨Quotient.lift k hk, k.continuous.quotient_lift hk⟩

private def fromRadialCell (i : J) : C(Space (radialCell (L i)), singleCone L v hv f) :=
  (fromOrdinaryCone L v hv f i).comp ⟨(chart L v hv i).symm, (chart L v hv i).symm.continuous⟩

private theorem fromRadialCell_chart (i : J) (t : I) (x : Space (L i)) :
    fromRadialCell L v hv f i (chart L v hv i (collapseMap _ (t, x))) =
      cylinder (wedgeBase L v hv) f (t, point _ i x) := by
  change fromOrdinaryCone L v hv f i
      ((chart L v hv i).symm (chart L v hv i (collapseMap _ (t, x)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem boundary_surjective (i : J) :
    Function.Surjective (radialBoundaryInclusion (L i)) := by
  intro x
  obtain ⟨s, hs, hx⟩ := x.property
  rw [← faceSimplex_eq_convexHull] at hx
  have hleft : s.toLeft = ∅ := hs.2.1.resolve_right (fun h => h)
  have hz : x.val.val (Sum.inl ()) = 0 :=
    hx.2.2 _ (by simp [← Finset.mem_toLeft, hleft])
  let a (w : W i) := x.val.val (Sum.inr w)
  have hsum : (∑ w : W i, a w) = 1 := by
    simpa [Fintype.sum_sum_type, hz, a] using hx.2.1
  have hs' : s.toRight ∈ L i := by
    rcases hs.2.2 with he | he
    · obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (∑ w : W i, a w) ≠ 0 by rw [hsum]; exact one_ne_zero)
      exact (hw (hx.2.2 _ (by simp [← Finset.mem_toRight, he]))).elim
    · exact he
  have ha : a ∈ realization (L i) := by
    refine ⟨s.toRight, hs', ?_⟩
    rw [← faceSimplex_eq_convexHull]
    exact ⟨fun w => hx.1 _, hsum, fun w hw => hx.2.2 _ (fun h => hw (Finset.mem_toRight.mpr h))⟩
  refine ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext (funext ?_))⟩
  rintro (_ | w)
  · exact hz.symm
  · rfl

private def onAttachment : C(radialAttachment L v hv f, singleCone L v hv f) := by
  let g := target (wedgeBase L v hv) f
  let k := ContinuousMap.sigma (fromRadialCell L v hv f)
  have agree (p) : g (attaching L v hv f p) = k (boundaryι L p) := by
    obtain ⟨i, a⟩ := p
    obtain ⟨x, rfl⟩ := boundary_surjective L i a
    change g (f (point _ i x)) =
      fromRadialCell L v hv f i (radialBoundaryInclusion (L i) x).val
    rw [← (markedRadialConeHomeomorph (L i) (hv i)).property.1 x, fromRadialCell_chart]
    exact (cylinder_top _ f (point _ i x)).symm
  exact (pushout.desc (TopCat.ofHom g) (TopCat.ofHom k) (TopCat.ext agree)).hom

private theorem onAttachment_target (y : Y) :
    onAttachment L v hv f (radialAttachmentTarget L v hv f y) = target (wedgeBase L v hv) f y :=
  congrArg (fun k : TopCat.of Y ⟶ TopCat.of (singleCone L v hv f) => k y)
    (pushout.inl_desc _ _ _)

private theorem onAttachment_cell (i : J) (x : Space (radialCell (L i))) :
    onAttachment L v hv f (radialCellInclusion L v hv f ⟨i, x⟩) =
      fromRadialCell L v hv f i x :=
  congrArg (fun k : TopCat.of (Σ i, Space (radialCell (L i))) ⟶
    TopCat.of (singleCone L v hv f) => k ⟨i, x⟩) (pushout.inr_desc _ _ _)

private def fromRadial : C(RadialReducedCone L v hv f, singleCone L v hv f) := by
  let m := onAttachment L v hv f
  have hspokes : ∀ x ∈ spokes L v hv f, m x = target (wedgeBase L v hv) f (f (wedgeBase L v hv)) := by
    intro x hx
    rcases hx with hx | ⟨⟨i, x⟩, rfl⟩
    · obtain rfl : x = radialAttachmentTarget L v hv f (f (wedgeBase L v hv)) := hx
      exact onAttachment_target L v hv f _
    · obtain ⟨t, ht⟩ := ((markedRadialConeHomeomorph (L i) (hv i)).property.2 x.val).mpr x.property
      change onAttachment L v hv f (radialCellInclusion L v hv f ⟨i, x.val⟩) = _
      rw [← ht, onAttachment_cell, fromRadialCell_chart, point_base]
      exact cylinder_spine _ f t
  have respects (x y) (h : (subsetSetoid (spokes L v hv f)).r x y) : m x = m y := by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact (hspokes x hx).trans (hspokes y hy).symm
  exact ⟨Quotient.lift m respects, m.continuous.quotient_lift respects⟩

private theorem fromRadial_toRadial :
    (fromRadial L v hv f).comp (toRadial L v hv f) = ContinuousMap.id _ := by
  apply cylinder_ext
  · intro y
    exact onAttachment_target L v hv f y
  · rintro ⟨t, x⟩
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with u | ⟨i, x⟩
      · cases u
        exact (onAttachment_target L v hv f _).trans (cylinder_spine _ f t).symm
      · change onAttachment L v hv f (radialCellInclusion L v hv f
          ⟨i, chart L v hv i (collapseMap _ (t, x))⟩) = cylinder _ f (t, point _ i x)
        rw [onAttachment_cell, fromRadialCell_chart]

private theorem toRadial_fromRadial :
    (toRadial L v hv f).comp (fromRadial L v hv f) = ContinuousMap.id _ := by
  let A := radialAttachment L v hv f
  let R := RadialReducedCone L v hv f
  have h : TopCat.ofHom ((toRadial L v hv f).comp (onAttachment L v hv f)) =
      TopCat.ofHom (radialQuotient L v hv f) := by
    apply pushout.hom_ext
    · apply TopCat.ext
      intro y
      change toRadial L v hv f (onAttachment L v hv f (radialAttachmentTarget L v hv f y)) =
        radialQuotient L v hv f (radialAttachmentTarget L v hv f y)
      rw [onAttachment_target]
      rfl
    · apply TopCat.ext
      rintro ⟨i, x⟩
      obtain ⟨z, rfl⟩ := (chart L v hv i).surjective x
      obtain ⟨⟨t, x⟩, rfl⟩ := Quotient.mk_surjective z
      change toRadial L v hv f (onAttachment L v hv f (radialCellInclusion L v hv f
        ⟨i, chart L v hv i (collapseMap _ (t, x))⟩)) = _
      rw [onAttachment_cell, fromRadialCell_chart]
      rfl
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (fun k : TopCat.of A ⟶ TopCat.of R => k x) h

/-- The coned-cell quotient is the reduced cylinder on the entire wedge. The
homeomorphism identifies the two copies of the original target pointwise. -/
def radialReducedConeHomeomorph :
    {e : RadialReducedCone L v hv f ≃ₜ ReducedCylinder (CompactWedgeFiniteFactor.base _) f //
      (∀ y, e (radialReducedTarget L v hv f y) = target (wedgeBase L v hv) f y) ∧
      (∀ i t x, e (radialPath L v hv f i (t, x)) =
        cylinder (wedgeBase L v hv) f (t, point _ i x))} :=
  ⟨{ toFun := fromRadial L v hv f
     invFun := toRadial L v hv f
     left_inv := DFunLike.congr_fun (toRadial_fromRadial L v hv f)
     right_inv := DFunLike.congr_fun (fromRadial_toRadial L v hv f)
     continuous_toFun := (fromRadial L v hv f).continuous
     continuous_invFun := (toRadial L v hv f).continuous },
    onAttachment_target L v hv f, by
      intro i t x
      change onAttachment L v hv f (radialCellInclusion L v hv f
        ⟨i, chart L v hv i (collapseMap _ (t, x))⟩) = _
      rw [onAttachment_cell, fromRadialCell_chart]⟩

/-- The ordinary radial attachment is based homotopy equivalent to the single
reduced cylinder. Its forward map is the spoke quotient followed by the
homeomorphism, and it identifies the original target pointwise. -/
def radialAttachmentEquivalence :
    let y := f (CompactWedgeFiniteFactor.base _)
    {E : BasedEquivalence (radialAttachmentTarget L v hv f y) (target (wedgeBase L v hv) f y) //
      E.forward = (⟨(radialReducedConeHomeomorph L v hv f).val,
        (radialReducedConeHomeomorph L v hv f).val.continuous⟩ : C(_, _)).comp
          (radialQuotient L v hv f) ∧
      ∀ z, E.forward (radialAttachmentTarget L v hv f z) = target (wedgeBase L v hv) f z} := by
  dsimp only
  let R := (radialSpokeCollapse L v hv f).val
  let E := radialReducedConeHomeomorph L v hv f
  let e : C(_, _) := ⟨E.val, E.val.continuous⟩
  let d : C(_, _) := ⟨E.val.symm, E.val.symm.continuous⟩
  let b := radialBase L v hv f
  let c := target (wedgeBase L v hv) f (f (wedgeBase L v hv))
  have he : e b = c := E.property.1 _
  have hd : d c = b := by
    change E.val.symm c = b
    rw [← he]
    exact E.val.symm_apply_apply b
  let F := e.comp R.forward
  let G := R.backward.comp d
  have hleft : G.comp F = R.backward.comp R.forward := by
    ext x
    change R.backward (E.val.symm (E.val (R.forward x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  let right : (F.comp G).HomotopyRel (ContinuousMap.id _) {c} :=
    { toFun := fun p => e (R.right (p.1, d p.2))
      continuous_toFun := e.continuous.comp
        (R.right.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd)))
      map_zero_left := fun z => congrArg e (R.right.apply_zero (d z))
      map_one_left := fun z =>
        (congrArg e (R.right.apply_one (d z))).trans (E.val.apply_symm_apply z)
      prop' := by
        intro t z hz
        obtain rfl : z = c := hz
        change e (R.right (t, d c)) = e ((R.forward.comp R.backward) (d c))
        rw [hd]
        exact congrArg e (R.right.eq_fst t (Set.mem_singleton b)) }
  exact ⟨⟨F, G, (congrArg e R.forward_point).trans he,
      (congrArg R.backward hd).trans R.backward_point, R.left.cast hleft.symm rfl, right⟩,
    congrArg (fun q => e.comp q) (radialSpokeCollapse L v hv f).property, by
      intro z
      change e (R.forward (radialAttachmentTarget L v hv f z)) = _
      rw [show R.forward = radialQuotient L v hv f from
        (radialSpokeCollapse L v hv f).property]
      exact E.property.1 z⟩

end Radial

end D5.S3.Geometry.Gluing.ReducedMappingCone
