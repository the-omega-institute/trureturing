/- GID: D5/S3/Topology/StableCategory/MarkCofaceNerve
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/MarkCofaceNerve
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cofacet nerve gives a categorical two-cover with overlapping marked faces. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.ExceptionalEdgeCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-! The marked cofacet nerve for Question 6.3 of Mosquera-Lois and Tanaka. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.MarkCofaceNerve

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open ExceptionalEdgeCover (avoiding)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen)
open SubdivisionCategoricalCover (hasCategoricalCover_double_subdivision)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private fence_pi from D5.S3.Topology.StableCategory.ExceptionalEdgeCover

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The union of the ambient vertex sets of a finite family of marks. -/
private def markUnion (s : Finset (Face K)) : Finset V := s.biUnion Subtype.val

private theorem markUnion_mono : Monotone (markUnion (K := K)) :=
  fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left Subtype.val h

private theorem markUnion_nonempty {s : Finset (Face K)} (hs : s.Nonempty) :
    (markUnion s).Nonempty := by
  obtain ⟨e, he⟩ := hs
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces e.property).1
  exact ⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩

/-- A nonempty family of marks spans a nerve face when its union is an
ambient face. -/
def cofacetNerve (K : PreAbstractSimplicialComplex V) (E : Finset (Face K)) :
    PreAbstractSimplicialComplex (Face K) where
  faces := {s | s.Nonempty ∧ s ⊆ E ∧ markUnion s ∈ K}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hE, hu⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    exact ⟨ht, hts.trans hE,
      (K.isRelLowerSet_faces hu).2 (markUnion_mono hts) (markUnion_nonempty ht)⟩

abbrev NerveFace (K : PreAbstractSimplicialComplex V) (E : Finset (Face K)) :=
  Face (cofacetNerve K E)

private theorem mem_cofacetNerve_iff_common_coface {E s : Finset (Face K)} :
    s ∈ cofacetNerve K E ↔
      s.Nonempty ∧ s ⊆ E ∧ ∃ c : Face K, ∀ e ∈ s, e ≤ c := by
  change (s.Nonempty ∧ s ⊆ E ∧ markUnion s ∈ K) ↔ _
  constructor
  · rintro ⟨hs, hE, hu⟩
    exact ⟨hs, hE, ⟨markUnion s, hu⟩,
      fun e he => Finset.subset_biUnion_of_mem Subtype.val he⟩
  · rintro ⟨hs, hE, c, hc⟩
    have hle : markUnion s ⊆ c.val := Finset.biUnion_subset.mpr hc
    exact ⟨hs, hE, (K.isRelLowerSet_faces c.property).2 hle (markUnion_nonempty hs)⟩

/-- In a finite ambient face poset, the common coface can be taken to be a
facet. -/
theorem mem_cofacetNerve_iff_common_cofacet [Finite (Face K)] {E s : Finset (Face K)} :
    s ∈ cofacetNerve K E ↔
      s.Nonempty ∧ s ⊆ E ∧
        ∃ c : Face K, (∀ d : Face K, c ≤ d → d = c) ∧ ∀ e ∈ s, e ≤ c := by
  classical
  let := Fintype.ofFinite (Face K)
  rw [mem_cofacetNerve_iff_common_coface]
  constructor
  · rintro ⟨hs, hE, c, hc⟩
    obtain ⟨m, hcm, hm⟩ :=
      Finset.exists_le_maximal (Finset.univ : Finset (Face K)) (Finset.mem_univ c)
    exact ⟨hs, hE, m, fun d hmd => le_antisymm (hm.2 (Finset.mem_univ d) hmd) hmd,
      fun e he => (hc e he).trans hcm⟩
  · rintro ⟨hs, hE, c, _, hc⟩
    exact ⟨hs, hE, c, hc⟩

/-- The ambient faces containing at least one mark. -/
def aboveMarks (E : Finset (Face K)) : Set (Face K) := {x | ∃ e ∈ E, e ≤ x}

/-- Send a marked coface to the family of all marks that it contains. -/
private def marksBelow (K : PreAbstractSimplicialComplex V) (E : Finset (Face K)) :
    aboveMarks E →o NerveFace K E where
  toFun x := by
    let s := E.filter (fun e : Face K => e.val ⊆ x.val.val)
    have hmem (e : Face K) : e ∈ s ↔ e ∈ E ∧ e ≤ x.val := Finset.mem_filter
    refine ⟨s, mem_cofacetNerve_iff_common_coface.mpr ?_⟩
    obtain ⟨e, he, hex⟩ := x.property
    exact ⟨⟨e, (hmem e).2 ⟨he, hex⟩⟩, fun f hf => ((hmem f).1 hf).1,
      x.val, fun f hf => ((hmem f).1 hf).2⟩
  monotone' := by
    intro x y hxy e he
    change e ∈ E.filter (fun f : Face K => f.val ⊆ x.val.val) at he
    change e ∈ E.filter (fun f : Face K => f.val ⊆ y.val.val)
    obtain ⟨hE, hex⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, hex.trans (show x.val.val ⊆ y.val.val from hxy)⟩

private theorem mem_marksBelow {E : Finset (Face K)} (x : aboveMarks E) (e : Face K) :
    e ∈ (marksBelow K E x).val ↔ e ∈ E ∧ e ≤ x.val :=
  Finset.mem_filter

/-- Send a nerve face to the ambient union of its marks. -/
def unionMarks (K : PreAbstractSimplicialComplex V) (E : Finset (Face K)) :
    NerveFace K E →o Face K where
  toFun s := ⟨markUnion s.val, by
    have hs : s.val.Nonempty ∧ s.val ⊆ E ∧ markUnion s.val ∈ K := s.property
    exact hs.2.2⟩
  monotone' := fun _ _ h => markUnion_mono h

private theorem unionMarks_comp_marksBelow_le (K : PreAbstractSimplicialComplex V)
    (E : Finset (Face K)) :
    (unionMarks K E).comp (marksBelow K E) ≤
      (OrderEmbedding.subtype (aboveMarks E)).toOrderHom := by
  intro x
  change markUnion (marksBelow K E x).val ⊆ x.val.val
  exact Finset.biUnion_subset.mpr (fun e he => ((mem_marksBelow x e).1 he).2)

/-- Transport the nerve fence to the marked cofaces and move the resulting
representative unions to a common ambient point. -/
private theorem categorical_aboveMarks_of_nerve [Finite (Face K)] {E : Finset (Face K)}
    (q : NerveFace K E →o NerveFace K E)
    (hq : EqvGen (· ≤ ·) OrderHom.id q)
    (hsame : ∀ ⦃s t : NerveFace K E⦄, s ≤ t → q s = q t)
    {p : Face K} (hjoin : ∀ s, EqvGen (· ≤ ·) (unionMarks K E (q s)) p) :
    Categorical (aboveMarks E) := by
  let := Fintype.ofFinite (Face K)
  let : Finite (NerveFace K E) := Finite.of_injective Subtype.val Subtype.val_injective
  let B := aboveMarks E
  let N := NerveFace K E
  let R := Set.range (q : N → N)
  let : Finite R := Finite.of_injective Subtype.val Subtype.val_injective
  let label (x : B) : R := ⟨q (marksBelow K E x), ⟨marksBelow K E x, rfl⟩⟩
  have label_eq {x y : B} (hxy : x ≤ y) : label x = label y :=
    Subtype.ext (hsame ((marksBelow K E).monotone hxy))
  let row (v : R → Face K) : B →o Face K :=
    ⟨fun x => v (label x), fun _ _ hxy => le_of_eq (congrArg v (label_eq hxy))⟩
  let repUnion (r : R) : Face K := unionMarks K E r.val
  let lift (f : N →o N) := (unionMarks K E).comp (f.comp (marksBelow K E))
  have nervePath : EqvGen (· ≤ ·) ((unionMarks K E).comp (marksBelow K E))
      (row repUnion) := by
    change EqvGen (· ≤ ·) (lift OrderHom.id) (lift q)
    exact map_fence lift (fun _ _ h => .rel _ _ (fun x =>
      (unionMarks K E).monotone (OrderHom.le_def.mp h (marksBelow K E x)))) hq
  have coordinatePath (r : R) : EqvGen (· ≤ ·) (repUnion r) p := by
    obtain ⟨s, hs⟩ := r.property
    change q s = r.val at hs
    change EqvGen (· ≤ ·) (unionMarks K E r.val) p
    rw [← hs]
    exact hjoin s
  have row_mono : Monotone row := by
    intro l r h x
    exact (show ∀ a, l a ≤ r a from h) (label x)
  have ambientPath : EqvGen (· ≤ ·) (row repUnion) (OrderHom.const B p) :=
    map_fence row (fun _ _ h => .rel _ _ (row_mono h))
      (fence_pi (f := repUnion) (g := fun _ => p) coordinatePath)
  exact ⟨p, .trans _ _ _ (.symm _ _ (.rel _ _ (unionMarks_comp_marksBelow_le K E)))
    (.trans _ _ _ nervePath ambientPath)⟩

/-- A categorical avoiding region and a nerve fence to discrete
representatives give a categorical lower two-cover after two subdivisions. -/
theorem hasCategoricalCover_double_subdivision_of_nerve [Finite (Face K)]
    (E : Finset (Face K)) (hA : Categorical (avoiding (E : Set (Face K))))
    (q : NerveFace K E →o NerveFace K E) (hq : EqvGen (· ≤ ·) OrderHom.id q)
    (hsame : ∀ ⦃s t : NerveFace K E⦄, s ≤ t → q s = q t)
    (connected : ∀ x y : Face K, EqvGen (· ≤ ·) x y) :
    HasCategoricalCover (NonemptyFiniteChains (NonemptyFiniteChains (Face K))) 2 := by
  obtain ⟨p, hp⟩ := hA
  refine hasCategoricalCover_double_subdivision ⟨p, hp⟩
    (categorical_aboveMarks_of_nerve q hq hsame (fun s => connected (unionMarks K E (q s)) p)) ?_
  intro x
  exact (Classical.em (x ∈ aboveMarks E)).elim Or.inr Or.inl

/-- The ambient union of a nerve face still contains a mark. -/
private def unionMarksToAbove (K : PreAbstractSimplicialComplex V) (E : Finset (Face K)) :
    NerveFace K E →o aboveMarks E where
  toFun s := ⟨unionMarks K E s, by
    have hs : s.val.Nonempty ∧ s.val ⊆ E ∧ markUnion s.val ∈ K := s.property
    obtain ⟨e, he⟩ := hs.1
    exact ⟨e, hs.2.1 he, Finset.subset_biUnion_of_mem Subtype.val he⟩⟩
  monotone' := fun _ _ h => (unionMarks K E).monotone h

/-- The upper marked region is categorical exactly when the nerve union map
is joined to a constant ambient map by a finite fence of order maps. -/
theorem categorical_aboveMarks_iff_unionMarks_nullhomotopic (E : Finset (Face K)) :
    Categorical (aboveMarks E) ↔
      ∃ p : Face K, EqvGen (· ≤ ·) (unionMarks K E) (OrderHom.const (NerveFace K E) p) := by
  constructor
  · rintro ⟨p, hp⟩
    let precompose (f : aboveMarks E →o Face K) := f.comp (unionMarksToAbove K E)
    refine ⟨p, ?_⟩
    change EqvGen (· ≤ ·) (precompose (OrderEmbedding.subtype (aboveMarks E)).toOrderHom)
      (precompose (OrderHom.const (aboveMarks E) p))
    exact map_fence precompose (fun _ _ h => .rel _ _ (fun s =>
      OrderHom.le_def.mp h (unionMarksToAbove K E s))) hp
  · rintro ⟨p, hp⟩
    let precompose (f : NerveFace K E →o Face K) := f.comp (marksBelow K E)
    refine ⟨p, .trans _ _ _ (.symm _ _ (.rel _ _ (unionMarks_comp_marksBelow_le K E))) ?_⟩
    change EqvGen (· ≤ ·) (precompose (unionMarks K E))
      (precompose (OrderHom.const (NerveFace K E) p))
    exact map_fence precompose (fun _ _ h => .rel _ _ (fun x =>
      OrderHom.le_def.mp h (marksBelow K E x))) hp

end D5.S3.Topology.StableCategory.MarkCofaceNerve
