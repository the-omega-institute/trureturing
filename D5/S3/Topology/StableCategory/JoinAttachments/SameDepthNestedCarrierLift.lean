/- GID: D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordinary subdivision preserves nested carriers and the graph bound. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers
import D5.S3.Topology.StableCategory.OrdinaryCollarContiguity
import D5.S3.Topology.StableCategory.OrderComplexNullhomotopy
import D5.S3.Topology.BarycentricRealization
import D5.S3.Topology.GraphRealization.SimplyConnected
import Mathlib.Data.Fintype.Option

/-!
# Subdivision of relative cone certificates

The meeting-face colouring lifts both base certificates on the ordinary
subdivision itself. On red the endpoint selects the greatest member of
the flag of old carriers over the nonempty red cut. On blue each image
flag has at most as many members as the bound on old image face sizes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.SameDepthNestedCarrierLift

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous faceImage sd skeleton)
open BarycentricNeighborhoodIteration (iteratedAmbient subdivision)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift
  (Simplicial comp_chains includeSubcomplex include_subcomplex_simplicial lift_iterates ofTotal)
open OrdinarySubdivisionMap (cutFace iterate)
open OrderComplexNullhomotopy (subdivisionMaximum subdivisionMaximum_spec)
open RelativeConeNestedCarriers
  (NestedFaceCarriers oldRed two_cover_of_relative_cone_nested_carriers)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone)
open RelativeDerivedContiguity (relativeDerived)
open ConnectedCategoryGraft (HasCategoricalCover)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Geometry.FiniteConeUnionWedge (realizationInclusion)
open TetrahedralCategoricalCover (two_regions_of_rank_of_graph_homotopies)
open TetrahedralGraphIteration (skeleton_reachable_of_preconnected_realization)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open RelativeDerivedConeColours (ImagesContiguous two_cover_of_relative_derived_cone)
open Relation (ReflTransGen)

open private vertex_face from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers
open private vertex_chain from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
open private collar_chain_symm descending_collar_maps mapCollar map_collar_simplicial vertexIn
  from D5.S3.Topology.StableCategory.OrdinaryCollarContiguity
open private first from D5.S3.Topology.OrdinaryCollarRetraction
open private exists_vertex_in_star from D5.S3.Topology.GeometricGraphTermination
open private identity_at_depth inclusion_image from
  D5.S3.Topology.StableCategory.TetrahedralCategoricalCover
open private faceOrderMap from D5.S3.Topology.OrdinarySubdivisionMap
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open private finite_at_depth from D5.S3.Topology.StableCategory.TetrahedralRepeatedRefinement

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

variable {V : Type} {A J : PreAbstractSimplicialComplex V}

private abbrev red (label : V → Fin 2) : V → Bool := fun v => decide (label v = 1)
private abbrev blue (label : V → Fin 2) : V → Bool := fun v => decide (label v = 0)

/-- The induced subcomplex on the complementary old colour. -/
abbrev oldBlue (J : PreAbstractSimplicialComplex V) (label : V → Fin 2) :=
  colourComplex J (blue label)

/-- A subdivision vertex is red precisely when its face meets old red. -/
def subdivisionLabel (label : V → Fin 2) (a : Face J) : Fin 2 :=
  if (cutFace (red label) a).Nonempty then 1 else 0

private theorem subdivisionLabel_red (label : V → Fin 2) (a : Face J) :
    subdivisionLabel label a = 1 ↔ (cutFace (red label) a).Nonempty := by
  by_cases h : (cutFace (red label) a).Nonempty <;>
    simp [subdivisionLabel, h]

private theorem subdivisionLabel_blue (label : V → Fin 2) (a : Face J) :
    subdivisionLabel label a = 0 ↔ a.val ∈ oldBlue J label := by
  constructor
  · intro ha
    have hcut : ¬ (cutFace (red label) a).Nonempty := by
      intro h
      exact Fin.zero_ne_one (ha.symm.trans ((subdivisionLabel_red label a).2 h))
    refine ⟨a.property, fun x hx => ?_⟩
    have hne : label x ≠ 1 := fun h =>
      hcut ⟨x, Finset.mem_filter.mpr ⟨hx, decide_eq_true h⟩⟩
    have hc : label x = 0 ∨ label x = 1 := by
      generalize label x = i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact decide_eq_true (hc.resolve_right hne)
  · intro ha
    have hcut : ¬ (cutFace (red label) a).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨hx, hr⟩ := Finset.mem_filter.mp
        (show x ∈ a.val.filter (fun y => red label y = true) from hx)
      exact Fin.zero_ne_one ((of_decide_eq_true (ha.2 x hx)).symm.trans (of_decide_eq_true hr))
    simp [subdivisionLabel, hcut]

/-- The complementary induced complex is the subdivision of old blue
using the face labels of the ambient subdivision. -/
theorem blue_subdivision_eq (label : V → Fin 2) :
    oldBlue (sd J) (subdivisionLabel label) = subdivision J (oldBlue J label) := by
  ext s
  change s ∈ oldBlue (sd J) (subdivisionLabel label) ↔ s ∈ subdivision J (oldBlue J label)
  constructor
  · intro hs
    exact ⟨hs.1.1, hs.1.2.1, fun a ha =>
      (subdivisionLabel_blue label a).mp (of_decide_eq_true (hs.2 a ha))⟩
  · intro hs
    exact ⟨⟨hs.1, hs.2.1, fun a _ => a.property⟩, fun a ha =>
      decide_eq_true ((subdivisionLabel_blue label a).mpr (hs.2.2 a ha))⟩

private def redCut (label : V → Fin 2) :
    {a : Face J // red (subdivisionLabel label) a = true} →o Face (oldRed J label) :=
  (first (red label)).comp
    ⟨fun a => ⟨a.val, (subdivisionLabel_red label a.val).mp (of_decide_eq_true a.property)⟩,
      fun _ _ h => h⟩

private def blueFace (label : V → Fin 2) :
    {a : Face J // blue (subdivisionLabel label) a = true} →o Face (oldBlue J label) :=
  ⟨fun a => ⟨a.val.val, (subdivisionLabel_blue label a.val).mp (of_decide_eq_true a.property)⟩,
    fun _ _ h => h⟩

private def ambientFace (p : Face J → Bool) : {a // p a = true} →o Face J :=
  ⟨Subtype.val, fun _ _ h => h⟩

private theorem chain_endpoint (hle : A ≤ J) {f : V → V}
    (h : ReflTransGen (ImagesContiguous A J) id f) : ∀ s ∈ A, s.image f ∈ J := by
  intro s hs
  rcases h.cases_tail with he | ⟨g, _, hgf⟩
  · simpa only [he, Finset.image_id] using (show s ∈ J from hle hs)
  · exact (J.isRelLowerSet_faces (hgf s hs)).2 Finset.subset_union_right
      ((A.isRelLowerSet_faces hs).1.image f)

private theorem collar_simplicial {W : Type} {K : PreAbstractSimplicialComplex W}
    (p : Face J → Bool) (f : {a // p a = true} →o Face K) : Simplicial (mapCollar p f) := by
  intro s hs
  simpa only [Finset.union_idempotent] using map_collar_simplicial p f s hs

/-- Cut the ambient face labels, then restrict the subdivision of the old chain
along the cut. -/
private theorem lift_through_cut [Finite V] (hle : A ≤ J) (p : Face J → Bool)
    (cut : {a // p a = true} →o Face A) (hcut : ∀ a, (cut a).val ⊆ a.val.val)
    (f : V → V) (h : ReflTransGen (ImagesContiguous A J) id f) :
    ReflTransGen Contiguous (mapCollar p (ambientFace p))
      (mapCollar p ((faceOrderMap f (chain_endpoint hle h)).comp cut)) := by
  have hid (s : Finset V) (hs : s ∈ A) : s.image id ∈ J := by
    simpa only [Finset.image_id] using (show s ∈ J from hle hs)
  let hf := chain_endpoint hle h
  let pre := mapCollar p cut
  let post : Vertex (sd J) → Vertex (sd J) := includeSubcomplex le_rfl
  let cutAmbient : {a // p a = true} →o Face J :=
    ⟨fun a => ⟨(cut a).val, hle (cut a).property⟩, fun _ _ hab => cut.monotone hab⟩
  have lifted := lift_iterates id f hid hf (vertex_chain hid hf h) 1
  have composed := comp_chains pre post (collar_simplicial p cut)
    (include_subcomplex_simplicial le_rfl) lifted
  have hstart : post ∘ ofTotal (iterate id hid 1).val (iterate id hid 1).property ∘ pre =
      mapCollar p cutAmbient := by
    funext v
    apply Subtype.ext
    apply Subtype.ext
    change ((cut (vertexIn v)).val.image id) = (cut (vertexIn v)).val
    exact Finset.image_id
  rw [hstart] at composed
  have hdesc : ReflTransGen Contiguous (mapCollar p (ambientFace p))
      (mapCollar p cutAmbient) :=
    descending_collar_maps p (ambientFace p) cutAmbient hcut
  exact hdesc.trans composed

private def extendRow {P K : PreAbstractSimplicialComplex V}
    (f : Vertex P → Vertex K) (a : V) : V :=
  if h : ({a} : Finset (V)) ∈ P then (f ⟨a, h⟩).val else a

private theorem extendRow_vertex {P K : PreAbstractSimplicialComplex V}
    (f : Vertex P → Vertex K) (a : Vertex P) :
    extendRow f a.val = (f a).val := by
  rw [extendRow, dite_eq_left a.property]

private theorem extendRow_image {P K : PreAbstractSimplicialComplex V}
    (f : Vertex P → Vertex K) {s : Finset (V)} (hs : s ∈ P) :
    s.image (extendRow f) = faceImage f hs := by
  ext y
  rw [Finset.mem_image, mem_faceImage_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let a : Vertex P := ⟨x, (P.isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)⟩
    exact ⟨a, hx, (extendRow_vertex f a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.val, ha, extendRow_vertex f a⟩

private theorem extend_chain {P K : PreAbstractSimplicialComplex V}
    {f g : Vertex P → Vertex K} (h : ReflTransGen Contiguous f g) :
    ReflTransGen (ImagesContiguous P K) (extendRow f) (extendRow g) := by
  refine ReflTransGen.lift extendRow ?_ _ _ h
  intro a b hab s hs
  rw [extendRow_image a hs, extendRow_image b hs]
  exact hab s hs

private theorem extend_ambient (p : Face J → Bool) :
    extendRow (mapCollar p (ambientFace p)) = id := by
  funext a
  by_cases h : ({a} : Finset (Face J)) ∈ colourComplex (sd J) p
  · exact extendRow_vertex (mapCollar p (ambientFace p)) ⟨a, h⟩
  · rw [extendRow, dite_eq_right h]
    rfl

private def carrierAt [Fintype V] (η : NestedFaceCarriers A J) (s : Face A)
    (x : {y // y ∈ s.val}) : Face J :=
  ⟨η.carrier x.val, η.face x.val (vertex_face s.property x.property)⟩

private def carrierFlag [Fintype V] (η : NestedFaceCarriers A J) : Face A →o Face (sd J) where
  toFun s := by
    refine ⟨s.val.attach.image (carrierAt η s), s.property |> A.isRelLowerSet_faces |>.1
      |>.attach |>.image _, ?_, fun a _ => a.property⟩
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    rcases η.nested s.val s.property x.val x.property y.val y.property with h | h
    · exact Or.inl (lt_of_le_of_ne h hab)
    · exact Or.inr (lt_of_le_of_ne h hab.symm)
  monotone' s t h := by
    intro a ha
    change a ∈ s.val.attach.image (carrierAt η s) at ha
    change a ∈ t.val.attach.image (carrierAt η t)
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨⟨x.val, h x.property⟩, Finset.mem_attach _ _, rfl⟩

private def redCarriers [Fintype V] (label : V → Fin 2)
    (η : NestedFaceCarriers (oldRed J label) J) :
    NestedFaceCarriers (oldRed (sd J) (subdivisionLabel label)) (sd J) where
  carrier a := if h : red (subdivisionLabel label) a = true then
    (carrierFlag η (redCut label ⟨a, h⟩)).val else ∅
  face a ha := by
    rw [dite_eq_left (ha.2 a (Finset.mem_singleton_self a))]
    exact (carrierFlag η (redCut label ⟨a, ha.2 a (Finset.mem_singleton_self a)⟩)).property
  nested s hs a ha b hb := by
    have ha' := hs.2 a ha
    have hb' := hs.2 b hb
    rw [dite_eq_left ha', dite_eq_left hb']
    by_cases hab : a = b
    · subst b
      exact Or.inl Finset.Subset.rfl
    · let flags := (carrierFlag η).comp (redCut label)
      rcases hs.1.2.1 ha hb hab with h | h
      · exact Or.inl (flags.monotone (show (⟨a, ha'⟩ : {u // red (subdivisionLabel label) u = true})
          ≤ ⟨b, hb'⟩ from h.le))
      · exact Or.inr (flags.monotone (show (⟨b, hb'⟩ : {u // red (subdivisionLabel label) u = true})
          ≤ ⟨a, ha'⟩ from h.le))

/-- The meeting-red colour inherits the nested-carrier certificate.
The new selector chooses the greatest old carrier over each red cut. -/
theorem red_nested_carriers_subdivide [Finite V] (label : V → Fin 2)
    (f : V → V) (h : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x) :
    ∃ (f' : Face J → Face J)
      (η' : NestedFaceCarriers (oldRed (sd J) (subdivisionLabel label)) (sd J)),
      ReflTransGen (ImagesContiguous (oldRed (sd J) (subdivisionLabel label)) (sd J)) id f' ∧
      ∀ a, ({a} : Finset (Face J)) ∈ oldRed (sd J) (subdivisionLabel label) →
        f' a ∈ η'.carrier a := by
  let : Fintype V := Fintype.ofFinite V
  let p := red (subdivisionLabel (J := J) label)
  have hle : oldRed J label ≤ J := fun _ hs => hs.1
  let small := (faceOrderMap f (chain_endpoint hle h)).comp (redCut label)
  let flags := (carrierFlag η).comp (redCut label)
  let top := (subdivisionMaximum J).comp flags
  have hsmall (a : {a // p a = true}) : small a ≤ top a := by
    intro y hy
    let s := redCut label a
    change y ∈ s.val.image f at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    let x' : {x // x ∈ s.val} := ⟨x, hx⟩
    have hc : carrierAt η s x' ∈ (flags a).val :=
      Finset.mem_image.mpr ⟨x', Finset.mem_attach _ _, rfl⟩
    have hsub := (subdivisionMaximum_spec (flags a)).2 _ hc
    exact hsub (select x (vertex_face s.property hx))
  have hcut (a : {a // p a = true}) : (redCut label a).val ⊆ a.val.val :=
    Finset.filter_subset _ _
  have hold := lift_through_cut hle p (redCut label) hcut f h
  have hup : ReflTransGen Contiguous (mapCollar p small) (mapCollar p top) :=
    collar_chain_symm (descending_collar_maps p top small hsmall)
  have hlift := extend_chain (hold.trans hup)
  rw [extend_ambient] at hlift
  refine ⟨extendRow (mapCollar p top), redCarriers label η, hlift, ?_⟩
  intro a ha
  let v : Vertex (oldRed (sd J) (subdivisionLabel label)) := ⟨a, ha⟩
  change extendRow (mapCollar p top) v.val ∈ (redCarriers label η).carrier v.val
  rw [extendRow_vertex _ v]
  change top (vertexIn v) ∈
    (if hc : p v.val = true then (flags ⟨v.val, hc⟩).val else ∅)
  have hv : p v.val = true := (vertexIn v).property
  rw [dite_eq_left hv]
  exact (subdivisionMaximum_spec (flags (vertexIn v))).1

/-- Cardinalities of the nonempty labels of a flag give distinct positive ranks. -/
private theorem flag_card_le {t : Finset (Face J)} (ht : t ∈ sd J) {n : ℕ}
    (hbound : ∀ a ∈ t, a.val.card ≤ n) : t.card ≤ n := by
  let rank (a : Face J) := a.val.card - 1
  have hcard : t.card ≤ (Finset.range n).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro a ha
      have hpos := Finset.card_pos.mpr (J.isRelLowerSet_faces a.property).1
      have hle := hbound a ha
      change rank a ∈ Finset.range n
      rw [Finset.mem_range]
      dsimp [rank]
      exact (Nat.sub_lt hpos Nat.one_pos).trans_le hle
    · intro a ha b hb h
      by_contra hab
      have hpa := Finset.card_pos.mpr (J.isRelLowerSet_faces a.property).1
      have hpb := Finset.card_pos.mpr (J.isRelLowerSet_faces b.property).1
      change a.val.card - 1 = b.val.card - 1 at h
      have he := congrArg (· + 1) h
      rw [Nat.sub_add_cancel hpa, Nat.sub_add_cancel hpb] at he
      rcases ht.2.1 ha hb hab with hlt | hlt
      · exact (Finset.card_lt_card hlt).ne he
      · exact (Finset.card_lt_card hlt).ne he.symm
  simpa only [Finset.card_range] using hcard

/-- Subdivision preserves a uniform image-face size bound on blue.
In particular a graph certificate lifts with bound two. -/
theorem blue_small_images_subdivide [Finite V] (label : V → Fin 2) (g : V → V)
    (h : ReflTransGen (ImagesContiguous (oldBlue J label) J) id g)
    (n : ℕ) (hcard : ∀ s ∈ oldBlue J label, (s.image g).card ≤ n) :
    ∃ g' : Face J → Face J,
      ReflTransGen (ImagesContiguous (oldBlue (sd J) (subdivisionLabel label)) (sd J)) id g' ∧
      ∀ s ∈ oldBlue (sd J) (subdivisionLabel label), (s.image g').card ≤ n := by
  let p := blue (subdivisionLabel (J := J) label)
  have hle : oldBlue J label ≤ J := fun _ hs => hs.1
  let u := (faceOrderMap g (chain_endpoint hle h)).comp (blueFace label)
  let row := mapCollar p u
  have hcut (a : {a // p a = true}) : (blueFace label a).val ⊆ a.val.val := fun _ hx => hx
  have hlift := extend_chain (lift_through_cut hle p (blueFace label) hcut g h)
  rw [extend_ambient] at hlift
  refine ⟨extendRow row, hlift, fun s hs => ?_⟩
  rw [extendRow_image row hs]
  apply flag_card_le (collar_simplicial p u s hs)
  intro a ha
  obtain ⟨v, _, rfl⟩ := (mem_faceImage_iff row hs a).mp ha
  exact hcard _ (blueFace label (vertexIn v)).property

/-- Both certificates lift to the same ordinary subdivision with the
meeting-red labelling. The conclusion supplies the inputs to the
relative cone two-cover theorem with that subdivision as retained base. -/
theorem nested_carriers_and_graph_subdivide [Finite V] (label : V → Fin 2)
    (f : V → V) (red_chain : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x)
    (g : V → V) (blue_chain : ReflTransGen (ImagesContiguous (oldBlue J label) J) id g)
    (graph_card : ∀ s ∈ oldBlue J label, (s.image g).card ≤ 2) :
    let label' : Face J → Fin 2 := subdivisionLabel label
    ∃ (f' g' : Face J → Face J) (η' : NestedFaceCarriers (oldRed (sd J) label') (sd J)),
      ReflTransGen (ImagesContiguous (oldRed (sd J) label') (sd J)) id f' ∧
      (∀ a, ({a} : Finset (Face J)) ∈ oldRed (sd J) label' → f' a ∈ η'.carrier a) ∧
      ReflTransGen (ImagesContiguous (oldBlue (sd J) label') (sd J)) id g' ∧
      ∀ s ∈ oldBlue (sd J) label', (s.image g').card ≤ 2 := by
  obtain ⟨f', η', hf', hs⟩ := red_nested_carriers_subdivide label f red_chain η select
  obtain ⟨g', hg', hc⟩ := blue_small_images_subdivide label g blue_chain 2 graph_card
  exact ⟨f', g', η', hf', hs, hg', hc⟩

private def optionLabel (label : V → Fin 2) : Option V → Fin 2 :=
  fun x => x.elim 0 label

private theorem option_colour (p : V → Bool) (q : Option V → Bool)
    (he : ∀ x, q (some x) = p x) :
    colourComplex (J.map Option.some) q = (colourComplex J p).map Option.some := by
  apply SetLike.ext
  intro s
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hq⟩
    exact ⟨t, ⟨ht, fun x hx => he x ▸ hq (some x) (Finset.mem_image_of_mem _ hx)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (he y).trans (ht.2 y hy)

private theorem image_some_map (s : Finset V) (f : V → V) :
    (s.image Option.some).image (Option.map f) = (s.image f).image Option.some := by
  rw [Finset.image_image, Finset.image_image]
  rfl

private theorem option_chain {f : V → V} (h : ReflTransGen (ImagesContiguous A J) id f) :
    ReflTransGen (ImagesContiguous (A.map Option.some) (J.map Option.some)) id (Option.map f) := by
  have step (u v : V → V) (huv : ImagesContiguous A J u v) :
      ImagesContiguous (A.map Option.some) (J.map Option.some) (Option.map u) (Option.map v) := by
    rintro _ ⟨s, hs, rfl⟩
    rw [image_some_map, image_some_map, ← Finset.image_union]
    exact ⟨_, huv s hs, rfl⟩
  have path := ReflTransGen.lift Option.map step _ _ h
  have hid : Option.map (id : V → V) = id := by
    funext v
    cases v <;> rfl
  change ReflTransGen (ImagesContiguous (A.map Option.some) (J.map Option.some))
    (Option.map id) (Option.map f) at path
  rwa [hid] at path

private def optionCarriers (η : NestedFaceCarriers A J)
    {B : PreAbstractSimplicialComplex (Option V)} (hB : B = A.map Option.some) :
    NestedFaceCarriers B (J.map Option.some) where
  carrier v := v.elim ∅ (fun x => (η.carrier x).image Option.some)
  face v hv := by
    rw [hB] at hv
    obtain ⟨s, hs, he⟩ := hv
    change s.image Option.some = {v} at he
    have hv' : v ∈ s.image Option.some := by rw [he]; exact Finset.mem_singleton_self v
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv'
    have hsingle := (A.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x)
    exact ⟨_, η.face x hsingle, rfl⟩
  nested s hs x hx y hy := by
    rw [hB] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (η.nested t ht a ha b hb).imp Finset.image_subset_image Finset.image_subset_image

private theorem cover_of_option_certificate [Finite V] (label : V → Fin 2)
    (f : V → V) (red_chain : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x)
    (g : V → V) (blue_chain : ReflTransGen (ImagesContiguous (oldBlue J label) J) id g)
    (graph_card : ∀ s ∈ oldBlue J label, (s.image g).card ≤ 2) :
    letI : Fintype V := Fintype.ofFinite V
    let L := Face (relativeDerived (cone none (J.map Option.some)) (J.map Option.some))
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision L (depth + 2)).1
      (finiteSpaceSubdivision L (depth + 2)).2 2 := by
  let : Fintype V := Fintype.ofFinite V
  have red_eq : oldRed (J.map Option.some) (optionLabel label) =
      (oldRed J label).map Option.some := option_colour _ _ (fun _ => rfl)
  have blue_eq : oldBlue (J.map Option.some) (optionLabel label) =
      (oldBlue J label).map Option.some := option_colour _ _ (fun _ => rfl)
  have fresh : Fresh none (J.map Option.some) := by
    rintro _ ⟨s, _, rfl⟩ hx
    rcases Finset.mem_image.mp hx with ⟨x, _, h⟩
    cases h
  have hred : ReflTransGen
      (ImagesContiguous (oldRed (J.map Option.some) (optionLabel label)) (J.map Option.some))
      id (Option.map f) := red_eq ▸ option_chain red_chain
  have hblue : ReflTransGen
      (ImagesContiguous (oldBlue (J.map Option.some) (optionLabel label)) (J.map Option.some))
      id (Option.map g) := blue_eq ▸ option_chain blue_chain
  let η' : NestedFaceCarriers (oldRed (J.map Option.some) (optionLabel label))
      (J.map Option.some) := optionCarriers η red_eq
  have hchoose (v : Option V) (hv : {v} ∈ oldRed (J.map Option.some) (optionLabel label)) :
      Option.map f v ∈ η'.carrier v := by
    have hs : {v} ∈ (oldRed J label).map Option.some := red_eq ▸ hv
    obtain ⟨s, hs, he⟩ := hs
    change s.image Option.some = {v} at he
    have hm : v ∈ s.image Option.some := by rw [he]; exact Finset.mem_singleton_self v
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    have hx' := ((oldRed J label).isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x)
    change some (f x) ∈ (η.carrier x).image Option.some
    exact Finset.mem_image_of_mem _ (select x hx')
  have hcard (s : Finset (Option V))
      (hs : s ∈ oldBlue (J.map Option.some) (optionLabel label)) :
      (s.image (Option.map g)).card ≤ 2 := by
    obtain ⟨t, ht, rfl⟩ := (show s ∈ (oldBlue J label).map Option.some from blue_eq ▸ hs)
    rw [image_some_map, Finset.card_image_of_injective _ (Option.some_injective V)]
    exact graph_card t ht
  exact two_cover_of_relative_cone_nested_carriers _ _ fresh (optionLabel label)
    (Option.map f) hred η' hchoose (Option.map g) hblue hcard

/-- Every ordinary subdivision of a base with the nested-carrier and graph
certificate has a stable categorical two-cover of its first relative cone. -/
theorem two_cover_of_iterated_base_subdivision [Finite V] (label : V → Fin 2)
    (f : V → V) (red_chain : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x)
    (g : V → V) (blue_chain : ReflTransGen (ImagesContiguous (oldBlue J label) J) id g)
    (graph_card : ∀ s ∈ oldBlue J label, (s.image g).card ≤ 2) (r : ℕ) :
    letI : Finite (iteratedAmbient J r).1 := finite_at_depth J r
    letI : Fintype (iteratedAmbient J r).1 := Fintype.ofFinite _
    let B := (iteratedAmbient J r).2
    let L := Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some))
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision L (depth + 2)).1
      (finiteSpaceSubdivision L (depth + 2)).2 2 := by
  have all (n : ℕ) : let B := iteratedAmbient J n
      ∃ (q : B.1 → Fin 2) (a b : B.1 → B.1)
        (C : NestedFaceCarriers (oldRed B.2 q) B.2),
        ReflTransGen (ImagesContiguous (oldRed B.2 q) B.2) id a ∧
        (∀ x, ({x} : Finset B.1) ∈ oldRed B.2 q → a x ∈ C.carrier x) ∧
        ReflTransGen (ImagesContiguous (oldBlue B.2 q) B.2) id b ∧
        ∀ s ∈ oldBlue B.2 q, (s.image b).card ≤ 2 := by
    induction n with
    | zero => exact ⟨label, f, g, η, red_chain, select, blue_chain, graph_card⟩
    | succ n ih =>
      obtain ⟨q, a, b, C, ha, hs, hb, hc⟩ := ih
      let : Finite (iteratedAmbient J n).1 := finite_at_depth J n
      obtain ⟨a', b', C', ha', hs', hb', hc'⟩ :=
        nested_carriers_and_graph_subdivide q a ha C hs b hb hc
      exact ⟨subdivisionLabel q, a', b', C', ha', hs', hb', hc'⟩
  let : Finite (iteratedAmbient J r).1 := finite_at_depth J r
  obtain ⟨q, a, b, C, ha, hs, hb, hc⟩ := all r
  exact cover_of_option_certificate q a ha C hs b hb hc

private theorem option_relcone_of_contractions [Fintype V] (label : V → Fin 2)
    (contracts : ∀ i, ∃ a : V, ({a} : Finset V) ∈ J ∧
      ReflTransGen (ImagesContiguous (colourComplex J (fun x => decide (label x = i))) J)
        id (fun _ => a)) :
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (J.map Option.some)) (J.map Option.some)))) 2 := by
  have fresh : Fresh none (J.map Option.some) := by
    rintro _ ⟨s, _, rfl⟩ hx
    rcases Finset.mem_image.mp hx with ⟨x, _, h⟩
    cases h
  apply two_cover_of_relative_derived_cone _ _ fresh (optionLabel label)
  intro i
  obtain ⟨a, ha, h⟩ := contracts i
  have hface : ({some a} : Finset (Option V)) ∈ J.map Option.some :=
    ⟨{a}, ha, Finset.image_singleton Option.some a⟩
  refine ⟨some a, hface, ?_⟩
  have he : colourComplex (J.map Option.some) (fun x => decide (optionLabel label x = i)) =
      (colourComplex J (fun x => decide (label x = i))).map Option.some :=
    option_colour _ _ (fun _ => rfl)
  rw [he]
  have hpath := option_chain h
  refine hpath.tail ?_
  rintro _ ⟨s, hs, rfl⟩
  have hne := ((colourComplex J _).isRelLowerSet_faces hs).1
  have himage : (s.image Option.some).image (Option.map (fun _ => a)) = {some a} := by
    rw [image_some_map, Finset.image_const hne, Finset.image_singleton]
  rw [himage, Finset.image_const (hne.image _), Finset.union_idempotent]
  exact hface

/-- Nullhomotopies of the graph inclusions of a four-coloured complex give,
over some ordinary subdivision of that prescribed base, a relative cone
with a categorical lower two-cover after one further ordinary subdivision. -/
theorem relative_cone_cover_of_graph_homotopies [Fintype V] (rank : V → Fin 4)
    (proper : ∀ s ∈ J, Set.InjOn rank (s : Set V))
    (b : Vertex J) (point : Space J)
    (graph_null : ∀ (B : PreAbstractSimplicialComplex V) (hBJ : B ≤ J),
      (∀ s ∈ B, s.card ≤ 2) →
      Nonempty ((realizationInclusion hBJ).Homotopy (ContinuousMap.const (Space B) point)))
    (connected : ∀ x y : Vertex J, (skeleton J).Reachable x y) :
    ∃ r, let B := (iteratedAmbient J r).2
        letI : Finite (iteratedAmbient J r).1 := finite_at_depth J r
        letI : Fintype (iteratedAmbient J r).1 := Fintype.ofFinite _
        HasCategoricalCover (PartialOrder.NonemptyFiniteChains
          (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  have hincl : ∀ (A : PreAbstractSimplicialComplex V) (hAJ : A ≤ J),
      (realizationInclusion (hAJ.trans (le_refl J))) = realizationInclusion hAJ :=
    fun _ _ => rfl
  obtain ⟨r, label, cuts⟩ :=
    two_regions_of_rank_of_graph_homotopies (le_refl J) rank proper b point
      (fun A hAJ hsize => (hincl A hAJ).symm ▸ graph_null A hAJ hsize) connected
  refine ⟨r, ?_⟩
  let B := (iteratedAmbient J r).2
  let : Finite (iteratedAmbient J r).1 := finite_at_depth J r
  let : Fintype (iteratedAmbient J r).1 := Fintype.ofFinite _
  apply option_relcone_of_contractions label
  intro i
  obtain ⟨c, hc⟩ := cuts i
  refine ⟨c.val, c.property, ?_⟩
  let P := colourComplex B (fun x => decide (label x = i))
  let inc := iterate id (inclusion_image (le_refl J)) r
  let f : Vertex P → Vertex B :=
    ofTotal inc.val (fun s (hs : s ∈ P) => inc.property s hs.1)
  have hid (v : Vertex P) : (f v).val = v.val :=
    congrFun (identity_at_depth J (inclusion_image (le_refl J)) r) v.val
  have hstart : extendRow f = id := by
    funext v
    by_cases hv : ({v} : Finset _) ∈ P
    · exact (extendRow_vertex f ⟨v, hv⟩).trans (hid ⟨v, hv⟩)
    · rw [extendRow, dite_eq_right hv]
      rfl
  have hpath := extend_chain hc
  change ReflTransGen (ImagesContiguous P B) (extendRow f) _ at hpath
  rw [hstart] at hpath
  refine hpath.tail ?_
  intro s hs
  rw [extendRow_image _ hs, Finset.image_const (P.isRelLowerSet_faces hs).1]
  have he : faceImage (fun _ : Vertex P => c) hs = {c.val} := by
    ext x
    rw [mem_faceImage_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨v, _, rfl⟩
      rfl
    · rintro rfl
      obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hs).1
      exact ⟨⟨v, (P.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)⟩, hv, rfl⟩
  rw [he, Finset.union_idempotent]
  exact c.property

private theorem simplyConnected_decEq {X : Type} (K : PreAbstractSimplicialComplex X)
    (d e : DecidableEq X) (h : SimplyConnectedSpace (@Space X d K)) :
    SimplyConnectedSpace (@Space X e K) := by
  cases Subsingleton.elim d e
  exact h

/-- A finite simply connected complex of dimension at most three has an
ordinary base subdivision whose first relative cone admits a categorical
lower two-cover after one ordinary subdivision of the cone face poset. -/
theorem relative_cone_cover_of_simply_connected_base [Finite V]
    [SimplyConnectedSpace (Space J)] (dimension : ∀ s ∈ J, s.card ≤ 4) :
    ∃ r, let B := (iteratedAmbient (sd J) r).2
        letI : Finite (iteratedAmbient (sd J) r).1 := finite_at_depth (sd J) r
        letI : Fintype (iteratedAmbient (sd J) r).1 := Fintype.ofFinite _
        HasCategoricalCover (PartialOrder.NonemptyFiniteChains
          (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  let : Fintype V := Fintype.ofFinite _
  let : Fintype (Face J) := Fintype.ofFinite _
  let : SimplyConnectedSpace (Space (sd J)) :=
    simplyConnected_decEq _ _ _
      (BarycentricRealization.realizationHomeomorph J).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨point⟩ := (inferInstance : Nonempty (Space (sd J)))
  obtain ⟨b, _⟩ := exists_vertex_in_star point
  have pos (s : Face J) : 0 < s.val.card :=
    Finset.card_pos.mpr (J.isRelLowerSet_faces s.property).1
  let rank (s : Face J) : Fin 4 :=
    ⟨s.val.card - 1, (Nat.sub_lt (pos s) Nat.one_pos).trans_le (dimension s.val s.property)⟩
  have proper (s : Finset (Face J)) (hs : s ∈ sd J) :
      Set.InjOn rank (s : Set (Face J)) := by
    intro a ha b hb he
    by_contra hne
    have hc := congrArg (fun q : Fin 4 => q.val + 1) he
    change a.val.card - 1 + 1 = b.val.card - 1 + 1 at hc
    rw [Nat.sub_add_cancel (pos a), Nat.sub_add_cancel (pos b)] at hc
    rcases hs.2.1 ha hb hne with h | h
    · exact (Finset.card_lt_card h).ne hc
    · exact (Finset.card_lt_card h).ne hc.symm
  apply relative_cone_cover_of_graph_homotopies rank proper b point ?_
    (skeleton_reachable_of_preconnected_realization (sd J))
  intro G hG hsize
  exact GraphRealization.SimplyConnected.homotopic_const
    G hsize (realizationInclusion hG) point

end

end D5.S3.Topology.StableCategory.JoinAttachments.SameDepthNestedCarrierLift
