/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Simplicial coverings lift depth-two certificates on prescribed relative cones. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSubcomplexGluing
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers

/-! Simplicial covers preserve depth-two certificates for relative cones. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSimplicialCover

open D5.S3.Topology.BarycentricGraphDistance (Face Vertex)
open RelativeDerivedConeColours (ImagesContiguous)
open RelativeConeNestedCarriers (NestedFaceCarriers embedded_subcone_categorical)
open RelativeConeSubcomplexGluing (OldComplement complementInclusion)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone)
open D5.S3.Topology.RelativeDerivedContiguity (relativeDerived)
open D5.S3.Topology.ConnectedCategoryGraft (Categorical)
open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase (ConeCoverAt)
open Relation (EqvGen ReflTransGen)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

noncomputable section

local instance (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

/-- A simplexwise bijective covering, presented only through the operations
needed by the transfer. The lift_unique field is the one-vertex uniqueness
clause. The restriction lemma below derives all above and below comparisons
from it. -/
structure FaceCover {V W : Type} [Fintype W]
    (J : PreAbstractSimplicialComplex V)
    (J' : PreAbstractSimplicialComplex W) where
  map : W → V
  face_image : ∀ {s : Face J'}, s.val.image map ∈ J
  image_injective : ∀ {s : Face J'}, Set.InjOn map s.val
  lift : ∀ (s : Face J) (a : W), map a ∈ s.val → Face J'
  lift_image : ∀ (s : Face J) (a : W) (ha : map a ∈ s.val),
    (lift s a ha).val.image map = s.val
  lift_anchor : ∀ (s : Face J) (a : W) (ha : map a ∈ s.val),
    a ∈ (lift s a ha).val
  lift_unique : ∀ (s : Face J) (a : W) (ha : map a ∈ s.val)
    (t : Face J'), t.val.image map = s.val → a ∈ t.val →
      t = lift s a ha

namespace FaceCover

variable {V W : Type} [Fintype W]
  {J : PreAbstractSimplicialComplex V}
  {J' : PreAbstractSimplicialComplex W}
  (C : FaceCover J J')

/-- A lifted subface is the restriction of the lifted larger face. -/
lemma lift_subface {r s : Face J} (hrs : r ≤ s) (a : W)
    (ha : C.map a ∈ r.val) :
    C.lift r a ha ≤ C.lift s a (hrs ha) := by
  let u := C.lift s a (hrs ha)
  let tval := u.val.filter (fun w => C.map w ∈ r.val)
  have hnon : tval.Nonempty := by
    exact ⟨a, Finset.mem_filter.mpr ⟨C.lift_anchor s a (hrs ha), ha⟩⟩
  have ht : tval ∈ J' :=
    (J'.isRelLowerSet_faces u.property).2 (Finset.filter_subset _ _) hnon
  let t : Face J' := ⟨tval, ht⟩
  have himage : t.val.image C.map = r.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro hv
      have hv' : v ∈ u.val.image C.map := by
        rw [C.lift_image]
        exact hrs hv
      obtain ⟨w, hw, hq⟩ := Finset.mem_image.mp hv'
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, hq⟩
      simpa [hq] using hv
  have hta : a ∈ t.val :=
    Finset.mem_filter.mpr ⟨C.lift_anchor s a (hrs ha), ha⟩
  have heq : t = C.lift r a ha := C.lift_unique r a ha t himage hta
  rw [← heq]
  exact Finset.filter_subset _ _

/-- Two arbitrary lifts of nested base faces compare once they share one
lifted vertex. This is the form used for monotone rows and carriers. -/
lemma shared_lift_subface {r s : Face J} (hrs : r ≤ s)
    (u : Face J') (v : Face J') (a : W)
    (hu : u.val.image C.map = r.val) (hv : v.val.image C.map = s.val)
    (hau : a ∈ u.val) (hav : a ∈ v.val) :
    u ≤ v := by
  have ha : C.map a ∈ r.val := by
    rw [← hu]
    exact Finset.mem_image_of_mem C.map hau
  have hua : u = C.lift r a ha := C.lift_unique r a ha u hu hau
  have hsa : C.map a ∈ s.val := hrs ha
  have hva : v = C.lift s a hsa := C.lift_unique s a hsa v hv hav
  rw [hua, hva]
  exact C.lift_subface hrs a ha

/-- An increasing comparison row can be lifted from a lifted source row. -/
theorem lift_order_comparison {α : Type} [Preorder α]
    (f g : α →o Face J) (hfg : f ≤ g)
    (f' : α →o Face J')
    (himage : ∀ x, (f' x).val.image C.map = (f x).val) :
    ∃ g' : α →o Face J',
      (∀ x, (g' x).val.image C.map = (g x).val) ∧ f' ≤ g' := by
  let anchor : α → W := fun x => Classical.choose (J'.isRelLowerSet_faces (f' x).property).1
  have anchor_mem (x : α) : anchor x ∈ (f' x).val :=
    Classical.choose_spec (J'.isRelLowerSet_faces (f' x).property).1
  have anchor_image (x : α) : C.map (anchor x) ∈ (f x).val := by
    rw [← himage x]
    exact Finset.mem_image_of_mem C.map (anchor_mem x)
  let next (x : α) := C.lift (g x) (anchor x) ((hfg x) (anchor_image x))
  have next_image (x : α) : (next x).val.image C.map = (g x).val :=
    C.lift_image _ _ _
  have next_anchor (x : α) : anchor x ∈ (next x).val := C.lift_anchor _ _ _
  have below (x : α) : f' x ≤ next x :=
    C.shared_lift_subface (hfg x) (f' x) (next x) (anchor x)
      (himage x) (next_image x) (anchor_mem x) (next_anchor x)
  refine ⟨⟨next, ?_⟩, next_image, below⟩
  intro x y hxy
  exact C.shared_lift_subface (g.monotone hxy) (next x) (next y) (anchor x)
    (next_image x) (next_image y) (next_anchor x)
    (below y (f'.monotone hxy (anchor_mem x)))

/-- A decreasing comparison row is the restriction of the lifted upper row. -/
theorem restrict_order_comparison {α : Type} [Preorder α]
    (f g : α →o Face J) (hgf : g ≤ f)
    (f' : α →o Face J')
    (himage : (∀ x, (f' x).val.image C.map = (f x).val)) :
    ∃ g' : α →o Face J',
      (∀ x, (g' x).val.image C.map = (g x).val) ∧ g' ≤ f' := by
  have filtered_nonempty (x : α) :
      ((f' x).val.filter fun w => C.map w ∈ (g x).val).Nonempty := by
    obtain ⟨v, hv⟩ := (J.isRelLowerSet_faces (g x).property).1
    have hx : v ∈ (f' x).val.image C.map := by
      rw [himage x]
      exact hgf x hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hv⟩⟩
  let g' : α →o Face J' :=
    { toFun := fun x =>
        ⟨_, (J'.isRelLowerSet_faces (f' x).property).2
          (Finset.filter_subset _ _) (filtered_nonempty x)⟩
      monotone' := by
        intro x y hxy w hw
        exact Finset.mem_filter.mpr
          ⟨f'.monotone hxy (Finset.mem_filter.mp hw).1,
            g.monotone hxy (Finset.mem_filter.mp hw).2⟩ }
  refine ⟨g', ?_, ?_⟩
  · intro x
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro hv
      have hv' : v ∈ (f' x).val.image C.map := by
        rw [himage x]
        exact hgf x hv
      obtain ⟨w, hw, hq⟩ := Finset.mem_image.mp hv'
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, hq⟩
      simpa [hq] using hv
  · intro x w hw
    exact (Finset.mem_filter.mp hw).1

/-- Both orientations of a finite order fence lift through a simplicial covering. -/
theorem lift_order_fence {α : Type} [Preorder α] {f g : α →o Face J}
    (path : EqvGen (· ≤ ·) f g) :
    (∀ f' : α →o Face J', (∀ x, (f' x).val.image C.map = (f x).val) →
      ∃ g' : α →o Face J',
        (∀ x, (g' x).val.image C.map = (g x).val) ∧ EqvGen (· ≤ ·) f' g') ∧
    (∀ g' : α →o Face J', (∀ x, (g' x).val.image C.map = (g x).val) →
      ∃ f' : α →o Face J',
        (∀ x, (f' x).val.image C.map = (f x).val) ∧ EqvGen (· ≤ ·) g' f') := by
  induction path with
  | rel f g h =>
    constructor
    · intro f' lift
      obtain ⟨g', images, comparison⟩ := C.lift_order_comparison f g h f' lift
      exact ⟨g', images, .rel _ _ comparison⟩
    · intro g' lift
      obtain ⟨f', images, comparison⟩ := C.restrict_order_comparison g f h g' lift
      exact ⟨f', images, .symm _ _ (.rel _ _ comparison)⟩
  | refl f => exact ⟨fun f' lift => ⟨f', lift, .refl _⟩, fun f' lift => ⟨f', lift, .refl _⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ first second =>
    constructor
    · intro f' lift
      obtain ⟨m', middle, h₁⟩ := first.1 f' lift
      obtain ⟨g', images, h₂⟩ := second.1 m' middle
      exact ⟨g', images, .trans _ _ _ h₁ h₂⟩
    · intro g' lift
      obtain ⟨m', middle, h₂⟩ := second.2 g' lift
      obtain ⟨f', images, h₁⟩ := first.2 m' middle
      exact ⟨f', images, .trans _ _ _ h₂ h₁⟩

/-- The full preimage of a subcomplex under a simplicial covering. -/
def pullback (A : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex W where
  faces := {s | s ∈ J' ∧ s.image C.map ∈ A}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(J'.isRelLowerSet_faces hs.1).1, ?_⟩
    intro t hts hne
    exact ⟨(J'.isRelLowerSet_faces hs.1).2 hts hne,
      (A.isRelLowerSet_faces hs.2).2 (Finset.image_subset_image hts) (hne.image _)⟩

private theorem pullback_le (A : PreAbstractSimplicialComplex V) : C.pullback A ≤ J' :=
  fun _ hs => hs.1

private theorem singleton_mem_of_mem {X : Type} {A : PreAbstractSimplicialComplex X}
    {s : Finset X} (hs : s ∈ A) {x : X} (hx : x ∈ s) : ({x} : Finset X) ∈ A :=
  (A.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)

private theorem project_image {f : V → V} {f' : W → W} {s : Finset W}
    (hf : ∀ x ∈ s, C.map (f' x) = f (C.map x)) :
    (s.image f').image C.map = (s.image C.map).image f := by
  simp only [Finset.image_image]
  exact Finset.image_congr fun x hx => hf x hx

private theorem mem_lifted_image_of_mem_base {s t : Face J'} {r : Face J}
    (hs : s.val.image C.map ⊆ r.val) (ht : t.val.image C.map = r.val)
    {a : W} (has : a ∈ s.val) (hat : a ∈ t.val) : s ≤ t :=
  C.shared_lift_subface (r := ⟨s.val.image C.map, C.face_image⟩) (s := r)
    hs s t a rfl ht has hat

/-- A contiguous vertex map has a contiguous lift from any existing simplicial lift. -/
theorem lift_contiguous {A : PreAbstractSimplicialComplex V}
    {f g : V → V} (hstep : ImagesContiguous A J f g)
    (f' : W → W)
    (hlift : ∀ x, ({x} : Finset W) ∈ C.pullback A → C.map (f' x) = f (C.map x))
    (hf' : ∀ s ∈ C.pullback A, s.image f' ∈ J') :
    ∃ g' : W → W, ImagesContiguous (C.pullback A) J' f' g' ∧
      (∀ x, ({x} : Finset W) ∈ C.pullback A → C.map (g' x) = g (C.map x)) ∧
      (∀ s ∈ C.pullback A, s.image g' ∈ J') := by
  have pair_face (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      ({f (C.map x), g (C.map x)} : Finset V) ∈ J := by
    have hbase : ({C.map x} : Finset V) ∈ A := by
      simpa only [Finset.image_singleton] using hx.2
    simpa only [Finset.image_singleton, Finset.singleton_union] using hstep _ hbase
  let edge (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) : Face J' :=
    C.lift ⟨_, pair_face x hx⟩ (f' x) (by rw [hlift x hx]; simp)
  have edge_image (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      (edge x hx).val.image C.map = {f (C.map x), g (C.map x)} :=
    C.lift_image _ _ _
  have edge_anchor (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      f' x ∈ (edge x hx).val := C.lift_anchor _ _ _
  have exists_value (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      ∃ y ∈ (edge x hx).val, C.map y = g (C.map x) := by
    apply Finset.mem_image.mp
    rw [edge_image x hx]
    simp
  let g' (x : W) :=
    if hx : ({x} : Finset W) ∈ C.pullback A then Classical.choose (exists_value x hx) else x
  have value_mem (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      g' x ∈ (edge x hx).val := by
    simpa only [g', dite_eq_left hx] using (Classical.choose_spec (exists_value x hx)).1
  have value_project (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      C.map (g' x) = g (C.map x) := by
    simpa only [g', dite_eq_left hx] using (Classical.choose_spec (exists_value x hx)).2
  have row : ImagesContiguous (C.pullback A) J' f' g' := by
    intro s hs
    let r : Face J := ⟨_, hstep _ hs.2⟩
    let u : Face J' := ⟨s.image f', hf' _ hs⟩
    obtain ⟨a, ha⟩ := (J'.isRelLowerSet_faces u.property).1
    have up : u.val.image C.map = (s.image C.map).image f :=
      C.project_image fun x hx => hlift x (singleton_mem_of_mem hs hx)
    have ur : u.val.image C.map ⊆ r.val := by
      rw [up]
      exact Finset.subset_union_left
    let t := C.lift r a (ur (Finset.mem_image_of_mem _ ha))
    have tp : t.val.image C.map = r.val := C.lift_image _ _ _
    have ut : u ≤ t :=
      C.mem_lifted_image_of_mem_base ur tp ha (C.lift_anchor _ _ _)
    have g'_sub : s.image g' ⊆ t.val := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hsmall := singleton_mem_of_mem hs hx
      have ex : (edge x hsmall).val.image C.map ⊆ r.val := by
        rw [edge_image x hsmall]
        have hm := Finset.mem_image_of_mem C.map hx
        exact Finset.insert_subset
          (Finset.mem_union_left _ (Finset.mem_image_of_mem f hm))
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem g hm)))
      exact C.mem_lifted_image_of_mem_base ex tp (edge_anchor x hsmall)
        (ut (Finset.mem_image_of_mem _ hx)) (value_mem x hsmall)
    exact (J'.isRelLowerSet_faces t.property).2 (Finset.union_subset ut g'_sub)
      ((J'.isRelLowerSet_faces u.property).1.mono Finset.subset_union_left)
  refine ⟨g', row, value_project, ?_⟩
  intro s hs
  exact (J'.isRelLowerSet_faces (row s hs)).2 Finset.subset_union_right
    (((C.pullback A).isRelLowerSet_faces hs).1.image _)

/-- A whole contiguity chain lifts from the actual inclusion of the preimage. -/
theorem lift_contiguity_chain {A : PreAbstractSimplicialComplex V} {f : V → V}
    (path : ReflTransGen (ImagesContiguous A J) id f) :
    ∃ f' : W → W, ReflTransGen (ImagesContiguous (C.pullback A) J') id f' ∧
      (∀ x, ({x} : Finset W) ∈ C.pullback A → C.map (f' x) = f (C.map x)) ∧
      (∀ s ∈ C.pullback A, s.image f' ∈ J') := by
  induction path with
  | refl =>
    exact ⟨id, .refl, fun _ _ => rfl, fun s hs => by simpa using hs.1⟩
  | tail _ step ih =>
    obtain ⟨f', lifted, project, simplicial⟩ := ih
    obtain ⟨g', comparison, project', simplicial'⟩ := C.lift_contiguous step f' project simplicial
    exact ⟨g', lifted.tail comparison, project', simplicial'⟩

/-- Nested carriers lift along the terminal vertex row. -/
theorem lift_nested_carriers {A : PreAbstractSimplicialComplex V}
    {f : V → V} {f' : W → W} (η : NestedFaceCarriers A J)
    (select : ∀ x, ({x} : Finset V) ∈ A → f x ∈ η.carrier x)
    (project : ∀ x, ({x} : Finset W) ∈ C.pullback A → C.map (f' x) = f (C.map x))
    (simplicial : ∀ s ∈ C.pullback A, s.image f' ∈ J') :
    ∃ η' : NestedFaceCarriers (C.pullback A) J',
      ∀ x, ({x} : Finset W) ∈ C.pullback A → f' x ∈ η'.carrier x := by
  have base_vertex (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :
      ({C.map x} : Finset V) ∈ A := by simpa only [Finset.image_singleton] using hx.2
  let liftAt (x : W) (hx : ({x} : Finset W) ∈ C.pullback A) :=
    C.lift ⟨η.carrier (C.map x), η.face _ (base_vertex x hx)⟩ (f' x)
      (by rw [project x hx]; exact select _ (base_vertex x hx))
  let liftValue (x : W) : Finset W :=
    if hx : ({x} : Finset W) ∈ C.pullback A then (liftAt x hx).val else ∅
  have nested_one {s : Finset W} (hs : s ∈ C.pullback A)
      {x y : W} (hx : x ∈ s) (hy : y ∈ s)
      (hxy : η.carrier (C.map x) ⊆ η.carrier (C.map y)) :
      liftValue x ⊆ liftValue y := by
    have hx₁ := singleton_mem_of_mem hs hx
    have hy₁ := singleton_mem_of_mem hs hy
    let u : Face J' := ⟨{f' x, f' y}, (J'.isRelLowerSet_faces (simplicial _ hs)).2
      (Finset.insert_subset (Finset.mem_image_of_mem _ hx)
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hy))) (by simp)⟩
    have uc : u.val.image C.map ⊆ η.carrier (C.map y) := by
      simp only [u, Finset.image_insert, Finset.image_singleton, project x hx₁, project y hy₁]
      exact Finset.insert_subset (hxy (select _ (base_vertex x hx₁)))
        (Finset.singleton_subset_iff.mpr (select _ (base_vertex y hy₁)))
    have uy : u ≤ liftAt y hy₁ :=
      C.mem_lifted_image_of_mem_base uc (C.lift_image _ _ _)
        (by simp [u]) (C.lift_anchor _ _ _)
    have xy : liftAt x hx₁ ≤ liftAt y hy₁ :=
      C.shared_lift_subface
        (r := ⟨_, η.face _ (base_vertex x hx₁)⟩)
        (s := ⟨_, η.face _ (base_vertex y hy₁)⟩)
        hxy _ _ (f' x) (C.lift_image _ _ _) (C.lift_image _ _ _)
        (C.lift_anchor _ _ _) (uy (by simp [u]))
    simpa only [liftValue, dite_eq_left hx₁, dite_eq_left hy₁] using
      (show (liftAt x hx₁).val ⊆ (liftAt y hy₁).val from xy)
  refine ⟨⟨liftValue, ?_, ?_⟩, ?_⟩
  · intro x hx
    simpa only [liftValue, dite_eq_left hx] using (liftAt x hx).property
  · intro s hs x hx y hy
    rcases η.nested _ hs.2 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
      with h | h
    · exact Or.inl (nested_one hs hx hy h)
    · exact Or.inr (nested_one hs hy hx h)
  · intro x hx
    simpa only [liftValue, dite_eq_left hx] using C.lift_anchor _ _ _

private def vertexImage (a : Vertex J') : Vertex J :=
  ⟨C.map a.val, by
    simpa only [Finset.image_singleton] using
      C.face_image (s := (⟨{a.val}, a.property⟩ : Face J'))⟩

include C in
/-- A covering preserves undomination of the original vertices. -/
theorem lift_undominated
    (undominated : ∀ (a : Vertex J) (w : V),
      (∀ F ∈ J, a.val ∈ F → insert w F ∈ J) → w = a.val)
    (a : Vertex J') (w : W)
    (enlarge : ∀ F ∈ J', a.val ∈ F → insert w F ∈ J') : w = a.val := by
  have project : C.map w = C.map a.val := by
    apply undominated (C.vertexImage a) (C.map w)
    intro F hF ha
    let t := C.lift ⟨F, hF⟩ a.val ha
    have enlarged := enlarge t.val t.property (C.lift_anchor _ _ _)
    have himage := C.face_image (s := (⟨insert w t.val, enlarged⟩ : Face J'))
    change (insert w t.val).image C.map ∈ J at himage
    have projected : t.val.image C.map = F := C.lift_image _ _ _
    rwa [Finset.image_insert, projected] at himage
  let t : Face J' := ⟨insert w {a.val}, enlarge _ a.property (by simp)⟩
  exact C.image_injective (s := t) (by simp [t]) (by simp [t]) project

include C in
/-- Nonisolation of each original vertex also lifts through the cover. -/
theorem lift_nonisolated
    (nonisolated : ∀ a : Vertex J, ∃ F : Face J,
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val)
    (a : Vertex J') : ∃ F : Face J', a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val := by
  obtain ⟨F, ha, w, hw, different⟩ := nonisolated (C.vertexImage a)
  let t := C.lift F a.val ha
  have hw' : w ∈ t.val.image C.map := by
    have projected : t.val.image C.map = F.val := C.lift_image _ _ _
    rwa [projected]
  obtain ⟨w', hmem, hmap⟩ := Finset.mem_image.mp hw'
  refine ⟨t, C.lift_anchor _ _ _, w', hmem, ?_⟩
  intro eq
  apply different
  change w = C.map a.val
  exact hmap.symm.trans (congrArg C.map eq)

end FaceCover

variable {V W : Type} [Fintype W]
  {J : PreAbstractSimplicialComplex V} {J' : PreAbstractSimplicialComplex W}
  (C : FaceCover J J')

include C in
/-- Two categorical subcone certificates and the intervening complement fence
lift through a simplicial covering. The original upstairs triangulation is retained. -/
theorem two_cover_of_simplicial_cover {G B : PreAbstractSimplicialComplex V} {o : W}
    (fresh : Fresh o J')
    (selections : ∀ A ∈ ({G, B} : Set (PreAbstractSimplicialComplex V)),
      ∃ f : V → V, ReflTransGen (ImagesContiguous A J) id f ∧
        ∃ η : NestedFaceCarriers A J, ∀ x, ({x} : Finset V) ∈ A → f x ∈ η.carrier x)
    (f : OldComplement G J →o Face J)
    (path : EqvGen (· ≤ ·) (complementInclusion G J) f)
    (lands : ∀ s, (f s).val ∈ B) :
    ConeCoverAt o J' 2 2 := by
  have subcone (A : PreAbstractSimplicialComplex V)
      (h : A ∈ ({G, B} : Set (PreAbstractSimplicialComplex V))) :
      Categorical {s : Face (relativeDerived (cone o J') J') |
        s.val ∈ RelativeConeNestedCarriers.embeddedSubcone (C.pullback A) J' o} := by
    obtain ⟨g, old, η, select⟩ := selections A h
    obtain ⟨g', lifted, project, simplicial⟩ := C.lift_contiguity_chain old
    obtain ⟨η', select'⟩ := C.lift_nested_carriers η select project simplicial
    exact embedded_subcone_categorical fresh (C.pullback_le A) g' lifted η' select'
  let pre : OldComplement (C.pullback G) J' →o OldComplement G J :=
    ⟨fun s => ⟨⟨s.val.val.image C.map, C.face_image⟩, fun h => s.property ⟨s.val.property, h⟩⟩,
      fun _ _ h => Finset.image_subset_image h⟩
  have prepath : EqvGen (· ≤ ·) ((complementInclusion G J).comp pre) (f.comp pre) :=
    map_fence (fun m : OldComplement G J →o Face J => m.comp pre)
      (fun _ _ h => .rel _ _ (OrderHom.le_def.mpr
        (fun s => (OrderHom.le_def.mp h) (pre s)))) path
  obtain ⟨f', images, lift⟩ := (C.lift_order_fence prepath).1
    (complementInclusion (C.pullback G) J') (fun _ => rfl)
  exact RelativeConeSubcomplexGluing.two_cover_of_subcomplex_complement fresh
    (subcone G (by simp)) (subcone B (by simp)) f' lift
    (fun x => ⟨(f' x).property, by
      rw [images x]
      change (f (pre x)).val ∈ B
      exact lands (pre x)⟩)

include C in
/-- A depth-two certificate above an undominated base with no isolated
vertices gives stable category exactly two on the prescribed lifted cone. -/
theorem stable_category_two_above_undominated_base {o : W}
    (fresh : Fresh o J')
    (undominated : ∀ (a : Vertex J) (w : V),
      (∀ F ∈ J, a.val ∈ F → insert w F ∈ J) → w = a.val)
    (nonisolated : ∀ a : Vertex J, ∃ F : Face J,
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val)
    (a : Vertex J') (cover : ConeCoverAt o J' 2 2) :
    IsLeast {k : ℕ | ∃ d, ConeCoverAt o J' d k} 2 := by
  refine ⟨⟨2, cover⟩, ?_⟩
  rintro k ⟨d, hk⟩
  exact RelativeConeDominatedBase.cover_lower_of_nontrivial_undominated_base fresh
    (C.lift_undominated undominated) (C.lift_nonisolated nonisolated) a d k hk

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSimplicialCover

open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSimplicialCover in
#print axioms two_cover_of_simplicial_cover

open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSimplicialCover in
#print axioms stable_category_two_above_undominated_base
