/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient vertex contiguity contractions give a two-cover of the relative derived cone. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.FiniteRelativeSimplicialCollapse
import D5.S3.Topology.RelativeDerivedContiguity
import D5.S3.Topology.StableCategory.RootedColourCover

/-! An ambient contiguity contraction of each old vertex colour transfers to
the relative derived cone, with all exterior vertices assigned colour 1. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh cone augmented_downward base_le_cone)
open RelativeDerivedContiguity
open BarycentricGraphDistance (Face)
open BarycentricBaseRigidity (Contiguous faceImage)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift (ofTotal of_total_simplicial)
open RootedColourCover (colourFaces has_categorical_cover_of_colour_fences)
open Relation (ReflTransGen)
open private faceMap ofTotal_faceImage from
  D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private mem_retainedBase_iff from D5.S3.Topology.RelativeDerivedContiguity
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

/-- Vertex maps are contiguous when the union of their images of every face is a face. -/
def ImagesContiguous {X Y : Type*} (A : PreAbstractSimplicialComplex X)
    (K : PreAbstractSimplicialComplex Y) (f g : X → Y) : Prop :=
  ∀ s ∈ A, s.image f ∪ s.image g ∈ K

private theorem vertex_chain {X Y : Type} {A : PreAbstractSimplicialComplex X}
    {K : PreAbstractSimplicialComplex Y} {f g : X → Y}
    (hf : ∀ s ∈ A, s.image f ∈ K) (hg : ∀ s ∈ A, s.image g ∈ K)
    (h : ReflTransGen (ImagesContiguous A K) f g) :
    ReflTransGen Contiguous (ofTotal f hf) (ofTotal g hg) := by
  induction h with
  | refl => exact .refl
  | @tail f' _ _ hstep ih =>
    have hleft (s) (hs : s ∈ A) : s.image f' ∈ K :=
      (K.isRelLowerSet_faces (hstep s hs)).2 Finset.subset_union_left
        ((A.isRelLowerSet_faces hs).1.image _)
    refine (ih hleft).tail (fun s hs => ?_)
    rw [ofTotal_faceImage, ofTotal_faceImage]
    exact hstep s hs

private theorem categorical_of_image_chain {X : Type} {K : PreAbstractSimplicialComplex X}
    (label : X → Fin 2) (i : Fin 2) (a : X) (ha : ({a} : Finset X) ∈ K)
    (h : ReflTransGen (ImagesContiguous (colourComplex K (fun x => decide (label x = i))) K)
      id (fun _ => a)) :
    Categorical (colourFaces K K label i) := by
  let A := colourComplex K (fun x => decide (label x = i))
  let D := colourFaces K K label i
  let restrict : D →o Face A :=
    ⟨fun s => ⟨s.val.val, s.property⟩, fun _ _ hst => hst⟩
  have hid : ∀ s ∈ A, s.image id ∈ K := fun s hs => by simpa using hs.1
  have hconst : ∀ s ∈ A, s.image (fun _ => a) ∈ K := fun s hs => by
    rw [Finset.image_const (A.isRelLowerSet_faces hs).1]
    exact ha
  let L := faceMap (ofTotal id hid) (of_total_simplicial id hid)
  let R := faceMap (ofTotal (fun _ => a) hconst) (of_total_simplicial _ hconst)
  have fence : Relation.EqvGen (· ≤ ·) L R :=
    OrdinaryContiguityLift.face_map_fence (of_total_simplicial id hid)
      (of_total_simplicial _ hconst) (vertex_chain hid hconst h)
  have start : L.comp restrict = (OrderEmbedding.subtype D).toOrderHom := by
    apply OrderHom.ext
    funext s
    apply Subtype.ext
    change faceImage (ofTotal id hid) (restrict s).property = s.val.val
    rw [ofTotal_faceImage]
    change (restrict s).val.image id = s.val.val
    rw [Finset.image_id]
    rfl
  let tip : Face K := ⟨{a}, ha⟩
  have finish : R.comp restrict = OrderHom.const D tip := by
    apply OrderHom.ext
    funext s
    apply Subtype.ext
    change faceImage (ofTotal (fun _ => a) hconst) (restrict s).property = {a}
    rw [ofTotal_faceImage]
    change (restrict s).val.image (fun _ => a) = {a}
    exact Finset.image_const (A.isRelLowerSet_faces (restrict s).property).1 a
  refine ⟨tip, ?_⟩
  rw [← start, ← finish]
  exact map_fence (fun f : Face A →o Face K => f.comp restrict)
    (fun _ _ hfg => .rel _ _ (fun s => (OrderHom.le_def.mp hfg) (restrict s))) fence

section Cone

variable {V : Type} [Fintype V]

/-- Exterior labels receive colour 1, and the retained vertices keep their colours. -/
def extendColour {J : PreAbstractSimplicialComplex V} {o : V} (label : V → Fin 2) :
    V ⊕ OutsideFace (cone o J) J → Fin 2 :=
  Sum.elim label (fun _ => 1)

private theorem exterior_contains_apex {J : PreAbstractSimplicialComplex V} {o : V}
    (s : OutsideFace (cone o J) J) : o ∈ s.val := by
  obtain ⟨hne, haug⟩ := s.property.1
  by_contra h
  rw [Finset.erase_eq_of_notMem h] at haug
  rcases haug with hempty | hbase
  · exact hne.ne_empty hempty
  · exact s.property.2 hbase

private def exterior {J : PreAbstractSimplicialComplex V} {o : V} (fresh : Fresh o J)
    (s : Finset V) (hs : AugmentedFace J s) : OutsideFace (cone o J) J := by
  have hnot : o ∉ s := by
    rcases hs with he | hbase
    · simp [he]
    · exact fresh s hbase
  refine ⟨insert o s, ⟨Finset.insert_nonempty _ _, ?_⟩,
    fun h => fresh _ h (Finset.mem_insert_self _ _)⟩
  simpa only [Finset.erase_insert hnot] using hs

private theorem old_face {J : PreAbstractSimplicialComplex V} {o : V}
    {s : Finset V} (hs : s ∈ J) :
    s.image (Sum.inl : V → V ⊕ OutsideFace (cone o J) J) ∈ relativeDerived (cone o J) J := by
  apply retainedBase_le (cone o J) J
  apply mem_retainedBase_iff.mpr
  have hleft : (s.image (Sum.inl : V → V ⊕ OutsideFace (cone o J) J)).toLeft = s := by
    ext v
    simp [Finset.mem_toLeft]
  refine ⟨hleft.symm ▸ hs, ?_⟩
  ext p
  simp [Finset.mem_toRight]

private theorem old_vertex {J : PreAbstractSimplicialComplex V} {o a : V}
    (ha : ({a} : Finset V) ∈ J) :
    ({Sum.inl a} : Finset (V ⊕ OutsideFace (cone o J) J)) ∈ relativeDerived (cone o J) J := by
  simpa only [Finset.image_singleton] using old_face (o := o) ha

private theorem mixed_step {J B : PreAbstractSimplicialComplex V} {o : V}
    {A : PreAbstractSimplicialComplex (V ⊕ OutsideFace (cone o J) J)}
    (hA : ∀ s ∈ A, mixedSimplex B Subtype.val s.toLeft
      (s.toRight : Set (OutsideFace (cone o J) J)))
    {f g : V → V} {F G : OutsideFace (cone o J) J →o OutsideFace (cone o J) J}
    (h : mixedContiguous B Subtype.val J Subtype.val f g F G) :
    ImagesContiguous A (relativeDerived (cone o J) J) (Sum.map f F) (Sum.map g G) := by
  have splitLeft (s : Finset (V ⊕ OutsideFace (cone o J) J))
      (u : V → V) (U : OutsideFace (cone o J) J → OutsideFace (cone o J) J) :
      (s.image (Sum.map u U)).toLeft = s.toLeft.image u := by
    ext v
    simp only [Finset.mem_toLeft, Finset.mem_image]
    constructor
    · rintro ⟨(x | x), hx, he⟩
      · exact ⟨x, hx, Sum.inl.inj he⟩
      · cases he
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Sum.inl x, hx, rfl⟩
  have splitRight (s : Finset (V ⊕ OutsideFace (cone o J) J))
      (u : V → V) (U : OutsideFace (cone o J) J → OutsideFace (cone o J) J) :
      (s.image (Sum.map u U)).toRight = s.toRight.image U := by
    ext v
    simp only [Finset.mem_toRight, Finset.mem_image]
    constructor
    · rintro ⟨(x | x), hx, he⟩
      · cases he
      · exact ⟨x, hx, Sum.inr.inj he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Sum.inr x, hx, rfl⟩
  intro s hs
  let t := s.image (Sum.map f F) ∪ s.image (Sum.map g G)
  change t.Nonempty ∧ mixedSimplex J
    (Subtype.val : OutsideFace (cone o J) J → Finset V) t.toLeft
    (t.toRight : Set (OutsideFace (cone o J) J))
  refine ⟨((A.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left, ?_⟩
  have htLeft : t.toLeft = s.toLeft.image f ∪ s.toLeft.image g := by
    rw [← splitLeft s f F, ← splitLeft s g G]
    ext v
    simp only [t, Finset.mem_toLeft, Finset.mem_union]
  have htRight : t.toRight = s.toRight.image F ∪ s.toRight.image G := by
    rw [← splitRight s f F, ← splitRight s g G]
    ext v
    simp only [t, Finset.mem_toRight, Finset.mem_union]
  rw [htLeft, htRight, Finset.coe_union, Finset.coe_image, Finset.coe_image]
  exact h s.toLeft s.toRight (hA s hs)

private def fixApex (o : V) (f : V → V) (x : V) : V :=
  if x = o then o else f x

omit [Fintype V] in
private theorem fixApex_id (o : V) : fixApex o id = id := by
  funext x
  by_cases h : x = o <;> simp [fixApex, h]

omit [Fintype V] in
private theorem image_fixApex {o : V} (f : V → V) {s : Finset V} (ho : o ∉ s) :
    s.image (fixApex o f) = s.image f := by
  apply Finset.image_congr
  intro x hx
  have hxo : x ≠ o := fun he => ho (he ▸ hx)
  simp [fixApex, hxo]

omit [Fintype V] in
private theorem image_fixApex_insert (o : V) (f : V → V) {s : Finset V} (ho : o ∉ s) :
    (insert o s).image (fixApex o f) = insert o (s.image f) := by
  rw [Finset.image_insert, image_fixApex f ho]
  simp [fixApex]

private theorem cone_contiguous {B J : PreAbstractSimplicialComplex V} {o : V}
    (fresh : Fresh o J) {f g : V → V} (h : ImagesContiguous B J f g) :
    ImagesContiguous (cone o B) (cone o J) (fixApex o f) (fixApex o g) := by
  intro s hs
  by_cases ho : o ∈ s
  · have row (u : V → V) : s.image (fixApex o u) = insert o ((s.erase o).image u) :=
      (congrArg (fun t : Finset V => t.image (fixApex o u)) (Finset.insert_erase ho).symm).trans
        (image_fixApex_insert o u (Finset.notMem_erase o s))
    rw [row f, row g, ← Finset.insert_union_distrib]
    have hface : AugmentedFace J ((s.erase o).image f ∪ (s.erase o).image g) := by
      rcases hs.2 with he | hb
      · exact Or.inl (by simp [he])
      · exact Or.inr (h _ hb)
    exact (exterior fresh _ hface).property.1
  · have hb : s ∈ B := by
      have haug := hs.2
      rw [Finset.erase_eq_of_notMem ho] at haug
      exact haug.resolve_left hs.1.ne_empty
    rw [image_fixApex f ho, image_fixApex g ho]
    exact base_le_cone o J (h _ hb)

private theorem cone_image {B J : PreAbstractSimplicialComplex V} {o : V}
    (fresh : Fresh o J) {f : V → V} (hf : ∀ s ∈ B, s.image f ∈ J) :
    ∀ s ∈ cone o B, s.image (fixApex o f) ∈ cone o J := by
  have h : ImagesContiguous B J f f := fun s hs => by
    simpa only [Finset.union_self] using hf s hs
  intro s hs
  simpa only [Finset.union_self] using cone_contiguous fresh h s hs

private theorem cone_image_outside {B J : PreAbstractSimplicialComplex V} {o : V}
    (fresh : Fresh o J) (f : V → V) :
    ∀ s ∈ cone o B, s ∉ B → s.image (fixApex o f) ∉ J := by
  intro s hs hnot hJ
  have ho := exterior_contains_apex (J := B) (o := o) ⟨s, hs, hnot⟩
  exact fresh _ hJ (by simpa [fixApex] using Finset.mem_image_of_mem (fixApex o f) ho)

private theorem cone_chain {B J : PreAbstractSimplicialComplex V} {o : V}
    (fresh : Fresh o J) (freshB : Fresh o B) {f g : V → V}
    (hf : ∀ s ∈ B, s.image f ∈ J) (hg : ∀ s ∈ B, s.image g ∈ J)
    (h : ReflTransGen (ImagesContiguous B J) f g) :
    ReflTransGen
      (fun u v : (V → V) × (OutsideFace (cone o B) B →o OutsideFace (cone o J) J) =>
        mixedContiguous B Subtype.val J Subtype.val u.1 v.1 u.2 v.2)
      (fixApex o f, outsideFaceImage _ (cone_image fresh hf) (cone_image_outside fresh f))
      (fixApex o g, outsideFaceImage _ (cone_image fresh hg) (cone_image_outside fresh g)) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hu (s) (hs : s ∈ B) : s.image u ∈ J :=
      (J.isRelLowerSet_faces (huv s hs)).2 Finset.subset_union_left
        ((B.isRelLowerSet_faces hs).1.image _)
    refine (ih hu).trans (relative_face_contiguity (fixApex o u) (fixApex o v)
      (cone_image fresh hu) (cone_image fresh hg)
      (cone_image_outside fresh u) (cone_image_outside fresh v) ?_ ?_ ?_
      (cone_contiguous fresh huv))
    · intro s hs
      rw [image_fixApex u (freshB s hs)]
      exact hu s hs
    · intro s hs
      rw [image_fixApex v (freshB s hs)]
      exact hg s hs
    · intro s hs
      rw [image_fixApex u (freshB s hs), image_fixApex v (freshB s hs)]
      exact huv s hs

private theorem blue_categorical (J : PreAbstractSimplicialComplex V) (o : V)
    (fresh : Fresh o J) (label : V → Fin 2) (a : V) (ha : ({a} : Finset V) ∈ J)
    (contract : ReflTransGen (ImagesContiguous (colourComplex J (fun x => decide (label x = 1))) J)
      id (fun _ => a)) :
    let K := relativeDerived (cone o J) J
    Categorical (colourFaces K K (extendColour label) 1) := by
  let P := OutsideFace (cone o J) J
  let X := V ⊕ P
  let K := relativeDerived (cone o J) J
  let blue := colourComplex J (fun x => decide (label x = 1))
  let Q := OutsideFace (cone o blue) blue
  let A := colourComplex K (fun x => decide (extendColour label x = 1))
  -- Project each exterior carrier to the apex and its blue support.
  let support (s : P) := (s.val.erase o).filter (fun x => label x = 1)
  have freshBlue : Fresh o blue := fun s hs => fresh s hs.1
  have support_face (s : P) : AugmentedFace J (support s) :=
    augmented_downward s.property.1.2 (Finset.filter_subset _ _)
  have support_blue (s : P) : AugmentedFace blue (support s) := by
    rcases support_face s with he | hs
    · exact Or.inl he
    · exact Or.inr ⟨hs, fun _ hx => decide_eq_true (Finset.mem_filter.mp hx).2⟩
  have support_mono : Monotone support :=
    fun _ _ h => Finset.filter_subset_filter _ (Finset.erase_subset_erase o h)
  let project : P →o P :=
    ⟨fun s => exterior fresh (support s) (support_face s),
      fun _ _ h => Finset.insert_subset_insert o (support_mono h)⟩
  let projectBlue : P →o Q :=
    ⟨fun s => exterior freshBlue (support s) (support_blue s),
      fun _ _ h => Finset.insert_subset_insert o (support_mono h)⟩
  let original : P →o P := ⟨id, fun _ _ h => h⟩
  have proj_le_original (s : P) : project s ≤ original s := by
    change insert o (support s) ⊆ s.val
    exact Finset.insert_subset_iff.mpr ⟨exterior_contains_apex s,
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have hsource (s : Finset X) (hs : s ∈ A) :
      mixedSimplex blue Subtype.val s.toLeft (s.toRight : Set P) := by
    have h : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set P) := hs.1
    refine ⟨fun hn => ⟨h.2.1 hn, ?_⟩, h.2.2⟩
    intro v hv
    exact hs.2 (.inl v) (Finset.mem_toLeft.mp hv)
  have inside_support (old : Finset V) (flag : Set P)
      (h : mixedSimplex blue Subtype.val old flag) (s : P) (hs : s ∈ flag) :
      old ⊆ support s := by
    intro x hx
    have hf := h.1 ⟨x, hx⟩
    have hblue : label x = 1 := of_decide_eq_true (hf.2 x hx)
    have hne : x ≠ o := fun e => fresh old hf.1 (e ▸ hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, h.2.2 s hs hx⟩, hblue⟩
  have inside_project (old : Finset V) (flag : Set P)
      (h : mixedSimplex blue Subtype.val old flag) (s : P) (hs : s ∈ flag) :
      old.image id ⊆ (project s).val := by
    rw [Finset.image_id]
    exact (inside_support old flag h s hs).trans (Finset.subset_insert _ _)
  have base_id (s : Finset V) (hs : s ∈ blue) : s.image id ∈ J := by
    simpa only [Finset.image_id] using hs.1
  let last : V → V := fun _ => a
  have base_last (s : Finset V) (hs : s ∈ blue) : s.image last ∈ J := by
    simpa only [last, Finset.image_const (blue.isRelLowerSet_faces hs).1] using ha
  let rank : P → ℕ := fun s => s.val.card
  have hrank : StrictMono rank := fun _ _ h => Finset.card_lt_card h
  have hbound (s : P) : rank s ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨H, hfirst, hlast, hstep⟩ :=
    fixedBase_interpolation blue (Subtype.val : P → Finset V)
      J (Subtype.val : P → Finset V) (fun _ _ h => h) rank hrank
      (Fintype.card V) hbound id original project proj_le_original base_id inside_project
  have reach (n : ℕ) : ReflTransGen (ImagesContiguous A K)
      (Sum.map id (H 0)) (Sum.map id (H n)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (mixed_step hsource (hstep n))
  have hidentity : (Sum.map id original : X → X) = id := by
    funext x
    cases x <;> rfl
  have first : ReflTransGen (ImagesContiguous A K) id (Sum.map id project) := by
    have hreach := reach (Fintype.card V + 1)
    rw [hfirst, hlast] at hreach
    change ReflTransGen (ImagesContiguous A K) ((Sum.map id original : X → X)) (Sum.map id project) at hreach
    rwa [hidentity] at hreach
  -- Pull the lifted contiguities on the blue cone back along this projection.
  let R (u v : (V → V) × (Q →o P)) :=
    mixedContiguous blue Subtype.val J Subtype.val u.1 v.1 u.2 v.2
  let combine (u : (V → V) × (Q →o P)) : X → X := Sum.map u.1 (u.2.comp projectBlue)
  have lift_step (u v : (V → V) × (Q →o P)) (h : R u v) :
      ImagesContiguous A K (combine u) (combine v) := by
    change ImagesContiguous A K (Sum.map u.1 (u.2.comp projectBlue))
      (Sum.map v.1 (v.2.comp projectBlue))
    apply mixed_step hsource
    intro old flag hflag
    have projected : mixedSimplex blue Subtype.val old (projectBlue '' flag) := by
      refine ⟨hflag.1, hflag.2.1.image projectBlue, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact (inside_support old flag hflag s hs).trans (Finset.subset_insert _ _)
    have step := h old (projectBlue '' flag) projected
    rw [Set.image_image, Set.image_image] at step
    exact step
  let startRow := outsideFaceImage _ (cone_image fresh base_id) (cone_image_outside fresh id)
  let lastRow := outsideFaceImage _ (cone_image fresh base_last) (cone_image_outside fresh last)
  let finish : X → X := combine (fixApex o last, lastRow)
  have row_chain : ReflTransGen R (fixApex o id, startRow) (fixApex o last, lastRow) :=
    cone_chain fresh freshBlue base_id base_last contract
  have start : combine (fixApex o id, startRow) = Sum.map id project := by
    funext x
    cases x with
    | inl v =>
      change Sum.inl (fixApex o id v) = Sum.inl v
      rw [fixApex_id]
      rfl
    | inr s =>
      apply congrArg (Sum.inr : P → X)
      apply Subtype.ext
      change (insert o (support s)).image (fixApex o id) = insert o (support s)
      rw [fixApex_id, Finset.image_id]
  have second : ReflTransGen (ImagesContiguous A K) (Sum.map id project) finish := by
    rw [← start]
    exact ReflTransGen.lift (r := R) (p := ImagesContiguous A K) combine lift_step _ _ row_chain
  -- The last image lies in the path with middle vertex labelled {o, a}.
  let tip : P := exterior fresh {a} (Or.inr ha)
  let apex : P := exterior fresh ∅ (Or.inl rfl)
  let eOld : Finset X := {Sum.inl a, Sum.inr tip}
  let eNew : Finset X := {Sum.inr apex, Sum.inr tip}
  have oldEdge : eOld ∈ K := by
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    change mixedSimplex J (Subtype.val : P → Finset V) eOld.toLeft (eOld.toRight : Set P)
    have hl : eOld.toLeft = {a} := by ext v; simp [eOld]
    have hr : eOld.toRight = {tip} := by ext p; simp [eOld]
    rw [hl, hr, Finset.coe_singleton]
    refine ⟨fun _ => ha, IsChain.singleton, ?_⟩
    intro p hp
    have hp' : p = tip := Set.mem_singleton_iff.mp hp
    subst p
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have newEdge : eNew ∈ K := by
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    change mixedSimplex J (Subtype.val : P → Finset V) eNew.toLeft (eNew.toRight : Set P)
    have hl : eNew.toLeft = ∅ := by ext v; simp [eNew]
    have hr : eNew.toRight = {apex, tip} := by ext p; simp [eNew]
    rw [hl, hr, Finset.coe_insert, Finset.coe_singleton]
    refine ⟨fun hn => (Finset.not_nonempty_empty hn).elim, IsChain.pair ?_, by simp⟩
    exact Finset.insert_subset_insert o (Finset.empty_subset _)
  have right_finish (s : P) :
      finish (Sum.inr s) = Sum.inr (if (support s).Nonempty then tip else apex) := by
    change Sum.inr (lastRow (projectBlue s)) = _
    apply congrArg (Sum.inr : P → X)
    apply Subtype.ext
    have ho : o ∉ support s := fun h => Finset.notMem_erase o s.val (Finset.mem_filter.mp h).1
    by_cases h : (support s).Nonempty
    · rw [ite_eq_left h]
      change (insert o (support s)).image (fixApex o last) = insert o {a}
      rw [image_fixApex_insert o last ho, show (support s).image last = {a} from
        Finset.image_const h a]
    · rw [ite_eq_right h]
      change (insert o (support s)).image (fixApex o last) = insert o ∅
      rw [image_fixApex_insert o last ho, Finset.not_nonempty_iff_eq_empty.mp h, Finset.image_empty]
  have collapse : ImagesContiguous A K finish (fun _ => Sum.inr tip) := by
    intro s hs
    have hn := (A.isRelLowerSet_faces hs).1
    let e := if s.toLeft.Nonempty then eOld else eNew
    have he : e ∈ K := by
      dsimp only [e]
      split_ifs <;> assumption
    have htip : Sum.inr tip ∈ e := by
      dsimp only [e]
      split_ifs <;> simp [eOld, eNew]
    rw [Finset.image_const hn]
    refine (K.isRelLowerSet_faces he).2 (Finset.union_subset ?_ (Finset.singleton_subset_iff.mpr htip))
      ((hn.image finish).mono Finset.subset_union_left)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    cases y with
    | inl v =>
      have hv := Finset.mem_toLeft.mpr hy
      have hne : s.toLeft.Nonempty := ⟨v, hv⟩
      have hvo : v ≠ o := fun eq => fresh _ ((hsource s hs).1 hne).1 (eq ▸ hv)
      change Sum.inl (fixApex o last v) ∈ e
      simp [e, ite_eq_left hne, fixApex, hvo, last, eOld]
    | inr p =>
      rw [right_finish]
      by_cases hne : s.toLeft.Nonempty
      · have hp : p ∈ (s.toRight : Set P) := Finset.mem_toRight.mpr hy
        have hproj := hne.mono (inside_support s.toLeft s.toRight (hsource s hs) p hp)
        simp [e, ite_eq_left hne, ite_eq_left hproj, eOld]
      · by_cases hproj : (support p).Nonempty <;> simp [e, hne, hproj, eNew]
  have tipFace : ({Sum.inr tip} : Finset X) ∈ K :=
    (K.isRelLowerSet_faces oldEdge).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (Finset.singleton_nonempty _)
  exact categorical_of_image_chain (extendColour label) 1 (.inr tip) tipFace
    ((first.trans second).tail collapse)

private theorem red_categorical (J : PreAbstractSimplicialComplex V) (o : V)
    (label : V → Fin 2) (a : V) (ha : ({a} : Finset V) ∈ J)
    (contract : ReflTransGen (ImagesContiguous (colourComplex J (fun x => decide (label x = 0))) J)
      id (fun _ => a)) :
    let K := relativeDerived (cone o J) J
    Categorical (colourFaces K K (extendColour label) 0) := by
  let P := OutsideFace (cone o J) J
  let X := V ⊕ P
  let K := relativeDerived (cone o J) J
  let A := colourComplex K (fun x => decide (extendColour label x = 0))
  let red := colourComplex J (fun x => decide (label x = 0))
  let row (f : V → V) : X → X := fun x => Sum.inl (f (Sum.elim id (fun _ => a) x))
  have noRight (s : Finset X) (hs : s ∈ A) (p : P) : Sum.inr p ∉ s := by
    intro hp
    have h := of_decide_eq_true (hs.2 (.inr p) hp)
    change (1 : Fin 2) = 0 at h
    exact Nat.one_ne_zero (congrArg Fin.val h)
  have redFace (s : Finset X) (hs : s ∈ A) : s.toLeft ∈ red := by
    have hsK : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set P) := hs.1
    have old_ne : s.toLeft.Nonempty := by
      obtain ⟨(v | p), hx⟩ := hsK.1
      · exact ⟨v, Finset.mem_toLeft.mpr hx⟩
      · exact (noRight s hs p hx).elim
    exact ⟨hsK.2.1 old_ne, fun v hv => hs.2 (.inl v) (Finset.mem_toLeft.mp hv)⟩
  have leftImage (s : Finset X) (hs : s ∈ A) (f : V → V) :
      s.image (row f) = (s.toLeft.image f).image Sum.inl := by
    have hleft : s.toLeft.image Sum.inl = s := by
      ext x
      cases x with
      | inl v => simp [Finset.mem_toLeft]
      | inr p => simp [noRight s hs p]
    calc
      s.image (row f) = (s.toLeft.image Sum.inl).image (row f) :=
        congrArg (fun t : Finset X => t.image (row f)) hleft.symm
      _ = (s.toLeft.image f).image Sum.inl := by
        rw [Finset.image_image, Finset.image_image]
        rfl
  have start : ImagesContiguous A K id (row id) := by
    intro s hs
    rw [Finset.image_id, show s.image (row id) = s.image id from
      Finset.image_congr (by
        intro x hx
        cases x with
        | inl v => rfl
        | inr p => exact (noRight s hs p hx).elim), Finset.image_id, Finset.union_self]
    exact hs.1
  have lift_step (f g : V → V) (h : ImagesContiguous red J f g) :
      ImagesContiguous A K (row f) (row g) := by
    intro s hs
    rw [leftImage s hs f, leftImage s hs g, ← Finset.image_union]
    exact old_face (h _ (redFace s hs))
  have lift_chain : ReflTransGen (ImagesContiguous A K) (row id) (fun _ => Sum.inl a) :=
    ReflTransGen.lift (r := ImagesContiguous red J) (p := ImagesContiguous A K)
      row lift_step _ _ contract
  exact categorical_of_image_chain (extendColour label) 0 (.inl a) (old_vertex ha)
    ((ReflTransGen.single start).trans lift_chain)

/-- Ambient vertex contractions in the retained base transfer to the two
colour regions of its relative derived cone. Each constant is a vertex of J. -/
theorem categorical_colours_of_relative_derived_cone
    (J : PreAbstractSimplicialComplex V) (o : V) (fresh : Fresh o J)
    (label : V → Fin 2)
    (contracts : ∀ i : Fin 2, ∃ a : V, ({a} : Finset V) ∈ J ∧
      ReflTransGen (ImagesContiguous (colourComplex J (fun x => decide (label x = i))) J)
        id (fun _ => a)) :
    let K := relativeDerived (cone o J) J
    ∀ i : Fin 2, Categorical (colourFaces K K (extendColour label) i) := by
  dsimp only
  intro i
  fin_cases i
  · obtain ⟨a, ha, h⟩ := contracts 0
    exact red_categorical J o label a ha h
  · obtain ⟨a, ha, h⟩ := contracts 1
    exact blue_categorical J o fresh label a ha h

/-- One ordinary subdivision gives a categorical lower two-cover under
ambient simplicial contractions of the two old colour regions. -/
theorem two_cover_of_relative_derived_cone
    (J : PreAbstractSimplicialComplex V) (o : V) (fresh : Fresh o J)
    (label : V → Fin 2)
    (contracts : ∀ i : Fin 2, ∃ a : V, ({a} : Finset V) ∈ J ∧
      ReflTransGen (ImagesContiguous (colourComplex J (fun x => decide (label x = i))) J)
        id (fun _ => a)) :
    HasCategoricalCover
      (PartialOrder.NonemptyFiniteChains (Face (relativeDerived (cone o J) J))) 2 :=
  has_categorical_cover_of_colour_fences (extendColour label)
    (categorical_colours_of_relative_derived_cone J o fresh label contracts)

end Cone

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
