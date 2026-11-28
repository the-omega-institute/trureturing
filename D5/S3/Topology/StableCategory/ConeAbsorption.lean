/- GID: D5/S3/Topology/StableCategory/ConeAbsorption
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ConeAbsorption
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative deformation into the exclusive cone gives an exact categorical two-cover. -/

import D5.S3.Topology.StableCategory.MovingAnchorMixedCone

/-!
# Complementary cone absorption

A relative fence on the second retained piece extends over the exclusive
cone. The resulting point cover preserves both old traces after two
ordinary subdivisions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open InheritedDepthConeAttachment (FixedFence)
open PartialOrder (NonemptyFiniteChains)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open Relation (EqvGen)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private glueInclusion glue_fence glue_inclusion glue_on_left glue_on_right from
  D5.S3.Topology.StableCategory.InheritedDepthConeAttachment
open private exterior_point_cover first_pointPiece_fence exclusive_mem_retainedPiece
  categorical_of_endpoint from D5.S3.Topology.StableCategory.MovingAnchorMixedCone
open private pointPiece_inter_old from D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone

variable {P V : Type} [PartialOrder P] [DecidableEq V]

namespace Attachment

variable (d : Attachment P V)

/-- The actual base faces whose vertices avoid the first trace. -/
def exclusiveBase (E₀ : Set P) : Set P :=
  {x | ∃ s : Face d.cone, d.IsExclusiveBase E₀ s ∧ (d.faceIso s).val = x}

/-- The exclusive base together with its exterior cone faces. -/
def exclusiveCone (E₀ : Set P) : Set P :=
  d.exclusiveBase E₀ ∪ {x | ∃ s ∈ d.exteriorPiece E₀ true, (d.faceIso s).val = x}

private theorem mem_exclusiveCone_iff (E₀ : Set P) {x : P} :
    x ∈ d.exclusiveCone E₀ ↔ ∃ s : Face d.cone,
      (∀ v ∈ s.val, ¬ d.trace E₀ ({v} : Finset V)) ∧ (d.faceIso s).val = x := by
  constructor
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ⟨s, hs.2, he⟩
    · refine ⟨s, ?_, he⟩
      intro v hv ht
      have h : true = false := hs.2.mp ⟨v, hv, ht⟩
      cases h
  · rintro ⟨s, hs, he⟩
    by_cases ha : d.apex ∈ s.val
    · refine Or.inr ⟨s, ⟨ha, ?_⟩, he⟩
      constructor
      · rintro ⟨v, hv, ht⟩
        exact (hs v hv ht).elim
      · intro h
        cases h
    · exact Or.inl ⟨s, ⟨ha, hs⟩, he⟩

theorem exclusiveCone_lower (E₀ : Set P) : IsLowerSet (d.exclusiveCone E₀) := by
  intro y x hxy hy
  obtain ⟨t, ht, he⟩ := (d.mem_exclusiveCone_iff E₀).mp hy
  have hyC : y ∈ d.coneRegion := he ▸ (d.faceIso t).property
  let xC : d.coneRegion := ⟨x, d.coneLower hxy hyC⟩
  let s := d.faceIso.symm xC
  have hs : (d.faceIso s).val = x := congrArg Subtype.val (d.faceIso.apply_symm_apply xC)
  have hst : s ≤ t := d.faceIso.le_iff_le.mp (show
    (d.faceIso s).val ≤ (d.faceIso t).val by simpa only [hs, he] using hxy)
  exact (d.mem_exclusiveCone_iff E₀).mpr ⟨s, fun v hv => ht v (hst hv), hs⟩

theorem exclusiveBase_subset_retainedPiece (E : Bool → Set P)
    (lower₀ : IsLowerSet (E false)) (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i) :
    d.exclusiveBase (E false) ⊆ d.retainedPiece (E true) := by
  rintro _ ⟨s, hs, rfl⟩
  exact exclusive_mem_retainedPiece d E lower₀ oldCover s hs

theorem exclusiveCone_inter_retainedPiece (E : Bool → Set P)
    (lower₀ : IsLowerSet (E false)) (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i) :
    d.exclusiveCone (E false) ∩ d.retainedPiece (E true) = d.exclusiveBase (E false) := by
  ext x
  constructor
  · rintro ⟨hx, hR⟩
    rcases hx with hJ | ⟨s, hs, rfl⟩
    · exact hJ
    · exact ((d.base_iff s).mp hR.choose hs.1).elim
  · intro hx
    exact ⟨Or.inl hx, d.exclusiveBase_subset_retainedPiece E lower₀ oldCover hx⟩

private theorem retainedPiece_lower {E : Set P} (lower : IsLowerSet E) :
    IsLowerSet (d.retainedPiece E) := by
  rintro y x hxy ⟨hy, hyE⟩
  have hx : x ∈ d.retained := d.retainedLower hxy hy
  have hRetained : (⟨x, hx⟩ : d.retained) ≤ ⟨y, hy⟩ := hxy
  exact ⟨hx, lower (d.retract.val.monotone hRetained) hyE⟩

/-- A nonempty exclusive cone contracts at the apex. An empty one can use
any ambient point as its constant. -/
private theorem exclusiveCone_categorical (E₀ : Set P) (ambientPoint : P) :
    Categorical (d.exclusiveCone E₀) := by
  classical
  let T := d.exclusiveCone E₀
  let inc : T →o P := (OrderEmbedding.subtype T).toOrderHom
  by_cases hT : Nonempty T
  · obtain ⟨x⟩ := hT
    obtain ⟨s, _, _⟩ := (d.mem_exclusiveCone_iff E₀).mp x.property
    have apexMem : ({d.apex} : Finset V) ∈ d.cone :=
      (d.cone.isRelLowerSet_faces (d.insert_apex s)).2
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty _)
    let tip : Face d.cone := ⟨{d.apex}, apexMem⟩
    have apexExcludes : ¬ d.trace E₀ ({d.apex} : Finset V) := by
      rintro ⟨_, hn, _⟩
      exact hn (Finset.mem_singleton_self _)
    have inCone (y : T) : y.val ∈ d.coneRegion := by
      obtain ⟨t, _, he⟩ := (d.mem_exclusiveCone_iff E₀).mp y.property
      exact he ▸ (d.faceIso t).property
    let support : T →o Face d.cone :=
      ⟨fun y => d.faceIso.symm ⟨y.val, inCone y⟩,
        fun _ _ h => d.faceIso.symm.monotone h⟩
    have support_eq (y : T) : (d.faceIso (support y)).val = y.val :=
      congrArg Subtype.val (d.faceIso.apply_symm_apply ⟨y.val, inCone y⟩)
    have supportExcludes (y : T) : ∀ v ∈ (support y).val, ¬ d.trace E₀ ({v} : Finset V) := by
      obtain ⟨t, ht, he⟩ := (d.mem_exclusiveCone_iff E₀).mp y.property
      have h : support y = t :=
        d.faceIso.injective (Subtype.ext ((support_eq y).trans he.symm))
      rw [h]
      exact ht
    let raisedFace (y : T) : Face d.cone :=
      ⟨insert d.apex (support y).val, d.insert_apex (support y)⟩
    have raisedMem (y : T) : (d.faceIso (raisedFace y)).val ∈ T := by
      refine (d.mem_exclusiveCone_iff E₀).mpr ⟨raisedFace y, ?_, rfl⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact apexExcludes
      · exact supportExcludes y v hv
    let raise : T →o T :=
      ⟨fun y => ⟨(d.faceIso (raisedFace y)).val, raisedMem y⟩, fun y z h =>
        d.faceIso.monotone (show raisedFace y ≤ raisedFace z from
          Finset.insert_subset_insert _ (support.monotone h))⟩
    let raised := inc.comp raise
    have inc_le : inc ≤ raised := by
      intro y
      have h : support y ≤ raisedFace y := by
        intro v hv
        exact Finset.mem_insert_of_mem hv
      change y.val ≤ (d.faceIso (raisedFace y)).val
      exact (support_eq y).symm.le.trans (d.faceIso.monotone h)
    have tip_le : OrderHom.const T (d.faceIso tip).val ≤ raised := by
      intro y
      change (d.faceIso tip).val ≤ (d.faceIso (raisedFace y)).val
      exact d.faceIso.monotone (show tip ≤ raisedFace y from
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    exact ⟨(d.faceIso tip).val, .trans _ _ _ (.rel _ _ inc_le) (.symm _ _ (.rel _ _ tip_le))⟩
  · have emptyMap : inc = OrderHom.const T ambientPoint := by
      apply OrderHom.ext
      funext x
      exact (hT ⟨x⟩).elim
    refine ⟨ambientPoint, ?_⟩
    change EqvGen (· ≤ ·) inc (OrderHom.const T ambientPoint)
    exact emptyMap.symm ▸ EqvGen.refl _

/-- Extend the retained fence by the identity on the exclusive cone. -/
theorem exclusiveCone_absorption_fence
    (E : Bool → Set P) (lower₀ : IsLowerSet (E false)) (lower₁ : IsLowerSet (E true))
    (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i)
    (deform : RelativeOrderFence (d.retainedPiece (E true)) (d.exclusiveBase (E false))) :
    RelativeOrderFence (d.exclusiveCone (E false) ∪ d.retainedPiece (E true))
      (d.exclusiveCone (E false)) := by
  let T := d.exclusiveCone (E false)
  let R := d.retainedPiece (E true)
  let J := d.exclusiveBase (E false)
  have lowerT : IsLowerSet T := d.exclusiveCone_lower _
  have lowerR : IsLowerSet R := d.retainedPiece_lower lower₁
  have overlap : T ∩ R ⊆ J := by
    change d.exclusiveCone (E false) ∩ d.retainedPiece (E true) ⊆ J
    rw [d.exclusiveCone_inter_retainedPiece E lower₀ oldCover]
  have coneSubset : T ⊆ T := Set.Subset.rfl
  obtain ⟨f, fence, lands⟩ := deform
  let glued := glueInclusion lowerT lowerR coneSubset overlap f
  have gluedFence : FixedFence (FixedOrderMaps.inclusion (T ∪ R) T) glued := by
    rw [← glue_inclusion lowerT lowerR coneSubset overlap]
    exact glue_fence lowerT lowerR coneSubset overlap fence
  refine ⟨glued, gluedFence, ?_⟩
  intro x
  change (glueInclusion lowerT lowerR coneSubset overlap f).val x ∈ T
  rcases x.property with hx | hx
  · rw [glue_on_left (hA := lowerT) (hB := lowerR) (hE := coneSubset) (hF := overlap) f x hx]
    exact hx
  · rw [glue_on_right (hA := lowerT) (hB := lowerR) (hE := coneSubset) (hF := overlap) f x hx]
    exact Or.inl (lands ⟨x.val, hx⟩)

/-- The point cover has the prescribed old intersections. The second-side
categorical fence is supplied by the relative deformation and the apex. -/
theorem cone_absorption_point_cover
    (E : Bool → Set P) (hE : ∀ i, E i ⊆ d.old)
    (lower₀ : IsLowerSet (E false)) (lower₁ : IsLowerSet (E true))
    (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i) (firstCat : Categorical (E false))
    (full : ∀ s : Face d.cone, d.apex ∉ s.val →
      (∀ v ∈ s.val, d.trace (E false) ({v} : Finset V)) → d.trace (E false) s.val)
    (deform : RelativeOrderFence (d.retainedPiece (E true)) (d.exclusiveBase (E false))) :
    let W := fun i => d.pointPiece (E i) (d.exteriorPiece (E false) i)
    (∀ x, ∃ i, x ∈ W i) ∧ (∀ i, W i ∩ d.old = E i) ∧ (∀ i, Categorical (W i)) := by
  dsimp only
  refine ⟨exterior_point_cover d E oldCover,
    fun i => pointPiece_inter_old d (hE i) (fun _ hs => hs.1), ?_⟩
  intro i
  cases i with
  | false =>
    let W₀ := d.pointPiece (E false) (d.exteriorPiece (E false) false)
    obtain ⟨f, fence, lands⟩ := first_pointPiece_fence d E (hE false) lower₀ full
    have path : EqvGen (· ≤ ·) (OrderEmbedding.subtype W₀).toOrderHom f.val :=
      map_fence (fun g : FixedOrderMaps W₀ (E false) => g.val)
        (fun _ _ h => .rel _ _ h) fence
    exact categorical_of_endpoint path lands firstCat
  | true =>
    let T := d.exclusiveCone (E false)
    let R := d.retainedPiece (E true)
    have union_eq : T ∪ R = d.pointPiece (E true) (d.exteriorPiece (E false) true) := by
      ext x
      constructor
      · rintro ((hx | hx) | hx)
        · exact Or.inl (d.exclusiveBase_subset_retainedPiece E lower₀ oldCover hx)
        · exact Or.inr hx
        · exact Or.inl hx
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
    rw [← union_eq]
    obtain ⟨f, fence, lands⟩ := d.exclusiveCone_absorption_fence E lower₀ lower₁ oldCover deform
    have path : EqvGen (· ≤ ·) (OrderEmbedding.subtype (T ∪ R : Set P)).toOrderHom f.val :=
      map_fence (fun g : FixedOrderMaps (T ∪ R) T => g.val)
        (fun _ _ h => .rel _ _ h) fence
    obtain ⟨ambientPoint, _⟩ := firstCat
    exact categorical_of_endpoint path lands (d.exclusiveCone_categorical (E false) ambientPoint)

/-- Two ordinary subdivisions give an exact categorical lower cover under
the exclusive-base relative fence hypothesis. -/
theorem cone_absorption_exact_two_cover [Finite P]
    (E : Bool → Set P) (hE : ∀ i, E i ⊆ d.old) (lower : ∀ i, IsLowerSet (E i))
    (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i) (firstCat : Categorical (E false))
    (full : ∀ s : Face d.cone, d.apex ∉ s.val →
      (∀ v ∈ s.val, d.trace (E false) ({v} : Finset V)) → d.trace (E false) s.val)
    (deform : RelativeOrderFence (d.retainedPiece (E true)) (d.exclusiveBase (E false))) :
    ∃ U : Bool → Set (NonemptyFiniteChains (NonemptyFiniteChains P)),
      (∀ s, ∃ i, s ∈ U i) ∧
      ∀ i, IsLowerSet (U i) ∧ Categorical (U i) ∧
        U i ∩ flagRegion d.old = flagRegion (E i) := by
  obtain ⟨points, old, categorical⟩ :=
    d.cone_absorption_point_cover E hE (lower false) (lower true) oldCover firstCat full deform
  exact categorical_lower_cover_double_subdivision lower oldCover points old categorical

end Attachment

end D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone
