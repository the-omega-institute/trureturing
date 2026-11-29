/- GID: D5/S3/Topology/StableCategory/RootedColourCover
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/RootedColourCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two vertex colours extend through local folds and exceptional edges. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.FiniteAlexanderDualCollapse
import D5.S3.Topology.StableCategory.DetachedApexMixedCone
import D5.S3.Topology.StableCategory.FacetClusterFold
import D5.S3.Topology.StableCategory.InducedCategoricalCover

/-! Vertex colouring of rooted simplex attachments. The local block decomposition
and its topological witnesses are hypotheses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.RootedColourCover

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open D5.S3.Geometry.FiniteAlexanderDualCollapse (simplex)
open FacetClusterFold (facesIn)
open InheritedDepthConeAttachment (FixedFence)
open OrdinaryCollarRetraction (colourComplex)
open PartialOrder (NonemptyFiniteChains)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open Relation (EqvGen)

open private map_fence categorical_of_meeting from D5.S3.Topology.SubdivisionCategoricalCover
open private meeting cut flags from D5.S3.Topology.StableCategory.InducedCategoricalCover
open private categorical_union_of_disjoint_lower from
  D5.S3.Topology.StableCategory.DetachedApexMixedCone
open private glueInclusion glue_fence glue_inclusion glue_on_left glue_on_right from
  D5.S3.Topology.StableCategory.InheritedDepthConeAttachment
open private categorical_of_endpoint from D5.S3.Topology.StableCategory.MovingAnchorMixedCone
open private trans_fence from D5.S3.Topology.StableCategory.FacetClusterFold

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

section Posets

variable {P : Type} [PartialOrder P] {R C : Set P}

private theorem relative_union_of_relative (hR : IsLowerSet R) (hC : IsLowerSet C)
    (localPath : RelativeOrderFence C R) : RelativeOrderFence (R ∪ C) R := by
  obtain ⟨last, path, lands⟩ := localPath
  have idSub : R ⊆ R := Set.Subset.rfl
  have overlap : R ∩ C ⊆ R := Set.inter_subset_left
  let glued := glueInclusion hR hC idSub overlap last
  have extended : FixedFence (FixedOrderMaps.inclusion (R ∪ C) R) glued := by
    rw [← glue_inclusion hR hC idSub overlap]
    exact glue_fence hR hC idSub overlap path
  refine ⟨glued, extended, ?_⟩
  intro x
  change (glueInclusion hR hC idSub overlap last).val x ∈ R
  rcases x.property with hx | hx
  · rw [glue_on_left (hA := hR) (hB := hC) (hE := idSub) (hF := overlap) last x hx]
    exact hx
  · rw [glue_on_right (hA := hR) (hB := hC) (hE := idSub) (hF := overlap) last x hx]
    exact lands ⟨x.val, hx⟩

/-- Glue the local fence and continue the ambient contraction of the old region. -/
private theorem categorical_union_of_relative (hR : IsLowerSet R) (hC : IsLowerSet C)
    (old : Categorical R) (localPath : RelativeOrderFence C R) :
    Categorical (R ∪ C) := by
  obtain ⟨last, path, lands⟩ := relative_union_of_relative hR hC localPath
  have fence : EqvGen (· ≤ ·) (OrderEmbedding.subtype (R ∪ C : Set P)).toOrderHom last.val :=
    map_fence (fun g : FixedOrderMaps (R ∪ C) R => g.val) (fun _ _ h => .rel _ _ h) path
  exact categorical_of_endpoint fence lands old

private theorem relative_of_disjoint (apart : Disjoint R C) (cat : Categorical C)
    {p : P} (hp : p ∈ R) (connected : ∀ x y : P, EqvGen (· ≤ ·) x y) :
    RelativeOrderFence C R := by
  obtain ⟨q, path⟩ := cat
  have walk : EqvGen (· ≤ ·) (OrderHom.const C q) (OrderHom.const C p) :=
    map_fence (OrderHom.const C) (fun _ _ h => .rel _ _ (fun _ => h)) (connected q p)
  let fixed (f : C →o P) : FixedOrderMaps C R :=
    ⟨f, fun s hs => (Set.disjoint_left.mp apart hs s.property).elim⟩
  have lifted : FixedFence (fixed (OrderEmbedding.subtype C).toOrderHom)
      (fixed (OrderHom.const C p)) :=
    map_fence fixed (fun _ _ h => .rel _ _ h) (.trans _ _ _ path walk)
  have start : fixed (OrderEmbedding.subtype C).toOrderHom =
      FixedOrderMaps.inclusion C R := Subtype.ext rfl
  rw [start] at lifted
  exact ⟨fixed (OrderHom.const C p), lifted, fun _ => hp⟩

end Posets

variable {V : Type}

private abbrev Complex (V : Type) := PreAbstractSimplicialComplex V

/-- Nonempty monochromatic faces as a subposet of a possibly larger complex. -/
abbrev colourFaces (A K : PreAbstractSimplicialComplex V) (label : V → Fin 2) (i : Fin 2) :
    Set (Face A) :=
  facesIn A (colourComplex K (fun x => decide (label x = i)))

private theorem singleton_mem {K : Complex V} {s : Finset V} {x : V}
    (hs : s ∈ K) (hx : x ∈ s) : ({x} : Finset V) ∈ K :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

private theorem colourFaces_lower (A K : Complex V) (label : V → Fin 2) (i : Fin 2) :
    IsLowerSet (colourFaces A K label i) := by
  intro t s hst ht
  have hsub : s.val ⊆ t.val := hst
  exact ⟨(K.isRelLowerSet_faces ht.1).2 hsub (A.isRelLowerSet_faces s.property).1,
    fun x hx => ht.2 x (hsub hx)⟩

private theorem colourFaces_sup (A R C : Complex V) (label : V → Fin 2) (i : Fin 2) :
    colourFaces A (R ⊔ C) label i = colourFaces A R label i ∪ colourFaces A C label i := by
  ext s
  change ((s.val ∈ R ∨ s.val ∈ C) ∧ (∀ x ∈ s.val, decide (label x = i) = true)) ↔ _
  constructor
  · rintro ⟨hR | hC, hm⟩
    · exact Or.inl ⟨hR, hm⟩
    · exact Or.inr ⟨hC, hm⟩
  · rintro (hR | hC)
    · exact ⟨Or.inl hR.1, hR.2⟩
    · exact ⟨Or.inr hC.1, hC.2⟩

private theorem colourFaces_congr {A R : Complex V} {f g : V → Fin 2}
    (agree : ∀ x, ({x} : Finset V) ∈ R → f x = g x) (i : Fin 2) :
    colourFaces A R f i = colourFaces A R g i := by
  ext s
  constructor
  · intro hs
    refine ⟨hs.1, fun x hx => ?_⟩
    simpa only [agree x (singleton_mem hs.1 hx)] using hs.2 x hx
  · intro hs
    refine ⟨hs.1, fun x hx => ?_⟩
    simpa only [← agree x (singleton_mem hs.1 hx)] using hs.2 x hx

/-- Both sides contain the gate, and all their shared vertices lie in it. -/
structure SimplexGate (R C : PreAbstractSimplicialComplex V) where
  gate : Finset V
  old_mem : gate ∈ R
  new_mem : gate ∈ C
  shared : ∀ x, ({x} : Finset V) ∈ R → ({x} : Finset V) ∈ C → x ∈ gate

private theorem SimplexGate.shared_subset {R C : Complex V} (d : SimplexGate R C)
    {s : Finset V} (hsR : s ∈ R) (hsC : s ∈ C) : s ⊆ d.gate :=
  fun x hx => d.shared x (singleton_mem hsR hx) (singleton_mem hsC hx)

/-- The local fence fixes the full gate. Its last row is the face image of a
vertex map and has values in the gate. -/
structure VertexFold (C : PreAbstractSimplicialComplex V) (gate : Finset V) where
  vertexMap : V → V
  last : FixedOrderMaps (Set.univ : Set (Face C)) {s | s.val ⊆ gate}
  path : EqvGen
    (fun f g : FixedOrderMaps (Set.univ : Set (Face C)) {s | s.val ⊆ gate} => f.val ≤ g.val)
    (FixedOrderMaps.inclusion _ _) last
  lands : ∀ s : (Set.univ : Set (Face C)), (last.val s).val ⊆ gate
  image_eq : ∀ s : (Set.univ : Set (Face C)), (last.val s).val = s.val.val.image vertexMap

/-- The piece is a cone away from faces containing one exceptional edge.
The main cone contains the gate and omits the exceptional edge. -/
structure ConeWithEdge (C : PreAbstractSimplicialComplex V) (gate : Finset V) where
  main : PreAbstractSimplicialComplex V
  main_le : main ≤ C
  gate_mem : gate ∈ main
  apex : V
  cone : ∀ s ∈ main, insert apex s ∈ main
  edge : Finset V
  edge_card : edge.card = 2
  edge_mem : edge ∈ C
  edge_missing : edge ∉ main
  outside : ∀ s ∈ C, s ∉ main → edge ⊆ s

/-- A root-first piece with its gate and one of the two local witnesses. -/
structure Attachment (R C : PreAbstractSimplicialComplex V) where
  gate : SimplexGate R C
  witness : Nonempty (VertexFold C gate.gate) ∨ Nonempty (ConeWithEdge C gate.gate)

private theorem VertexFold.fixes {C : Complex V} {gate : Finset V} (f : VertexFold C gate)
    {x : V} (hxC : ({x} : Finset V) ∈ C) (hxg : x ∈ gate) : f.vertexMap x = x := by
  let s : (Set.univ : Set (Face C)) := ⟨⟨{x}, hxC⟩, Set.mem_univ _⟩
  have eq : (f.last.val s).val = ({x} : Finset V) :=
    congrArg Subtype.val (f.last.property s (Finset.singleton_subset_iff.mpr hxg))
  rw [f.image_eq s] at eq
  change ({x} : Finset V).image f.vertexMap = {x} at eq
  rw [Finset.image_singleton] at eq
  exact Finset.singleton_inj.mp eq

private theorem VertexFold.extend_colours {A R C : Complex V} (d : SimplexGate R C)
    (f : VertexFold C d.gate) (hC : C ≤ A) (old : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ x, ({x} : Finset V) ∈ R → label x = old x) ∧
      ∀ i : Fin 2, RelativeOrderFence (colourFaces A C label i) (colourFaces A R label i) := by
  classical
  let label (x : V) := if ({x} : Finset V) ∈ R then old x else old (f.vertexMap x)
  have agree (x : V) (hx : ({x} : Finset V) ∈ R) : label x = old x := ite_eq_left hx
  have copied (x : V) (hx : ({x} : Finset V) ∈ C) : label x = old (f.vertexMap x) := by
    by_cases hxR : ({x} : Finset V) ∈ R
    · rw [agree x hxR, f.fixes hx (d.shared x hxR hx)]
    · exact ite_eq_right hxR
  refine ⟨label, agree, ?_⟩
  intro i
  let D := colourFaces A C label i
  let E := colourFaces A R label i
  let inC : D →o (Set.univ : Set (Face C)) :=
    ⟨fun s => ⟨⟨s.val.val, s.property.1⟩, Set.mem_univ _⟩, fun _ _ h => h⟩
  let inA : Face C →o Face A := ⟨fun s => ⟨s.val, hC s.property⟩, fun _ _ h => h⟩
  let lift (row : FixedOrderMaps (Set.univ : Set (Face C)) {s | s.val ⊆ d.gate}) :
      FixedOrderMaps D E :=
    ⟨(inA.comp row.val).comp inC, fun s hs => by
      apply Subtype.ext
      have eq := row.property (inC s) (d.shared_subset hs.1 s.property.1)
      exact congrArg (fun face : Face C => face.val) eq⟩
  have start : lift (FixedOrderMaps.inclusion _ _) = FixedOrderMaps.inclusion D E :=
    Subtype.ext (OrderHom.ext _ _ (funext fun _ => rfl))
  have path : EqvGen (fun u v : FixedOrderMaps D E => u.val ≤ v.val)
      (FixedOrderMaps.inclusion D E) (lift f.last) := by
    rw [← start]
    exact map_fence lift (fun _ _ h => .rel _ _ (fun s =>
      inA.monotone (OrderHom.le_def.mp h (inC s)))) f.path
  refine ⟨lift f.last, path, ?_⟩
  intro s
  have hg := f.lands (inC s)
  have row_mem : ((lift f.last).val s).val ∈ R :=
    (R.isRelLowerSet_faces d.old_mem).2 hg (C.isRelLowerSet_faces (f.last.val (inC s)).property).1
  refine ⟨row_mem, ?_⟩
  intro y hy
  have himage : y ∈ s.val.val.image f.vertexMap := by
    change y ∈ (f.last.val (inC s)).val at hy
    rw [f.image_eq (inC s)] at hy
    exact hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp himage
  have hyR := singleton_mem row_mem hy
  apply decide_eq_true
  calc
    label (f.vertexMap x) = old (f.vertexMap x) := agree _ hyR
    _ = label x := (copied x (singleton_mem s.property.1 hx)).symm
    _ = i := of_decide_eq_true (s.property.2 x hx)

private theorem categorical_in_cone {A M : Complex V} (hM : M ≤ A) (a : V)
    (tip : ({a} : Finset V) ∈ M) (cone : ∀ s ∈ M, insert a s ∈ M)
    {D : Set (Face A)} (inCone : ∀ s ∈ D, s.val ∈ M) : Categorical D := by
  let raised : D →o Face A :=
    ⟨fun s => ⟨insert a s.val.val, hM (cone _ (inCone s.val s.property))⟩,
      fun _ _ h => Finset.insert_subset_insert a h⟩
  let p : Face A := ⟨{a}, hM tip⟩
  have up : (OrderEmbedding.subtype D).toOrderHom ≤ raised :=
    fun _ _ hx => Finset.mem_insert_of_mem hx
  have down : OrderHom.const D p ≤ raised :=
    fun _ => Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  exact ⟨p, .trans _ _ _ (.rel _ _ up) (.symm _ _ (.rel _ _ down))⟩

/-- Peel the new colour region across a nonempty trace using faces of the main cone. -/
private theorem cone_relative_fence_on {A R C M : Complex V} (gate : Finset V)
    (shared : ∀ {s : Finset V}, s ∈ R → s ∈ C → s ⊆ gate)
    (hM : M ≤ A) (a : V) (cone : ∀ s ∈ M, insert a s ∈ M)
    (label : V → Fin 2) (i : Fin 2)
    (inCone : ∀ s ∈ colourFaces A C label i, s.val ∈ M)
    {b : V} (hbi : label b = i)
    (trace_lands : ∀ s ∈ colourFaces A C label i,
      insert b (s.val ∩ gate) ∈ R ∧ insert b (s.val ∩ gate) ∈ M) :
    RelativeOrderFence (colourFaces A C label i) (colourFaces A R label i) := by
  classical
  let D := colourFaces A C label i
  let E := colourFaces A R label i
  let trace (s : Finset V) := s ∩ gate
  have trace_mono : Monotone trace := fun _ _ h => Finset.inter_subset_inter h le_rfl
  have trace_le (s : Finset V) : trace s ⊆ s := Finset.inter_subset_left
  have cross (s t : D) (hst : s ≤ t) (hs : s.val ∈ E) : s.val.val ⊆ trace t.val.val := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hst hx, shared hs.1 s.property.1 hx⟩
  let row (F : Finset V → Finset V) (hF : Monotone F)
      (keep : ∀ s, trace s ⊆ F s) (mem : ∀ s : D, F s.val.val ∈ M) :
      FixedOrderMaps D E := by
    let f (s : D) : Face A := if s.val ∈ E then s.val else ⟨F s.val.val, hM (mem s)⟩
    refine ⟨⟨f, ?_⟩, fun _ hs => ite_eq_left hs⟩
    intro s t hst
    have hfaces : s.val ≤ t.val := hst
    change f s ≤ f t
    by_cases ht : t.val ∈ E
    · have hs : s.val ∈ E := colourFaces_lower A R label i hfaces ht
      rw [show f s = s.val from ite_eq_left hs, show f t = t.val from ite_eq_left ht]
      exact hfaces
    · have et : f t = ⟨F t.val.val, hM (mem t)⟩ := ite_eq_right ht
      by_cases hs : s.val ∈ E
      · rw [show f s = s.val from ite_eq_left hs, et]
        exact (cross s t hst hs).trans (keep t.val.val)
      · have es : f s = ⟨F s.val.val, hM (mem s)⟩ := ite_eq_right hs
        rw [es, et]
        exact hF hst
  have row_new (F : Finset V → Finset V) (hF : Monotone F)
      (keep : ∀ s, trace s ⊆ F s) (mem : ∀ s : D, F s.val.val ∈ M)
      (s : D) (hs : s.val ∉ E) : ((row F hF keep mem).val s).val = F s.val.val := by
    change (if s.val ∈ E then s.val else (⟨F s.val.val, hM (mem s)⟩ : Face A)).val = _
    rw [ite_eq_right hs]
  have compare {u v : FixedOrderMaps D E} (h : ∀ s : D, s.val ∉ E →
      (u.val s).val ⊆ (v.val s).val) : u.val ≤ v.val := by
    intro s
    by_cases hs : s.val ∈ E
    · change u.val s ≤ v.val s
      rw [u.property s hs, v.property s hs]
    · exact h s hs
  have add_mono (x : V) : Monotone (insert x : Finset V → Finset V) :=
    fun _ _ h => Finset.insert_subset_insert x h
  have add_le (x : V) (s : Finset V) : s ⊆ insert x s :=
    fun _ hy => Finset.mem_insert_of_mem hy
  let F (s : Finset V) := insert a s
  let G (s : Finset V) := insert a (trace s)
  let H (s : Finset V) := insert b (trace s)
  let I (s : Finset V) := insert a (H s)
  have Hmem (s : D) : H s.val.val ∈ M := (trace_lands s.val s.property).2
  have monoF : Monotone F := add_mono a
  have monoG : Monotone G := monoF.comp trace_mono
  have monoH : Monotone H := (add_mono b).comp trace_mono
  have monoI : Monotone I := monoF.comp monoH
  have keepF (s : Finset V) : trace s ⊆ F s := (trace_le s).trans (add_le a s)
  have keepG (s : Finset V) : trace s ⊆ G s := add_le a (trace s)
  have keepH (s : Finset V) : trace s ⊆ H s := add_le b (trace s)
  have keepI (s : Finset V) : trace s ⊆ I s := (keepH s).trans (add_le a (H s))
  have Fmem (s : D) : F s.val.val ∈ M := cone _ (inCone s.val s.property)
  have Gmem (s : D) : G s.val.val ∈ M :=
    (M.isRelLowerSet_faces (Fmem s)).2 (add_mono a (trace_le s.val.val))
      ⟨a, Finset.mem_insert_self _ _⟩
  have Imem (s : D) : I s.val.val ∈ M := cone _ (Hmem s)
  let up := row F monoF keepF Fmem
  let middle := row G monoG keepG Gmem
  let last := row H monoH keepH Hmem
  let bridge := row I monoI keepI Imem
  have up_val := row_new F monoF keepF Fmem
  have middle_val := row_new G monoG keepG Gmem
  have last_val := row_new H monoH keepH Hmem
  have bridge_val := row_new I monoI keepI Imem
  have first_le : (FixedOrderMaps.inclusion D E).val ≤ up.val := by
    apply compare
    intro s hs
    change s.val.val ⊆ (up.val s).val
    rw [up_val s hs]
    exact add_le a _
  have middle_le : middle.val ≤ up.val := by
    apply compare
    intro s hs
    rw [middle_val s hs,
      up_val s hs]
    exact add_mono a (trace_le _)
  have bridge_le : middle.val ≤ bridge.val := by
    apply compare
    intro s hs
    rw [middle_val s hs,
      bridge_val s hs]
    exact add_mono a (add_le b (trace _))
  have last_le : last.val ≤ bridge.val := by
    apply compare
    intro s hs
    rw [last_val s hs,
      bridge_val s hs]
    exact add_le a _
  refine ⟨last, .trans _ _ _ (.rel _ _ first_le)
    (.trans _ _ _ (.symm _ _ (.rel _ _ middle_le))
      (.trans _ _ _ (.rel _ _ bridge_le) (.symm _ _ (.rel _ _ last_le)))), ?_⟩
  intro s
  by_cases hs : s.val ∈ E
  · rw [last.property s hs]
    exact hs
  · change (last.val s).val ∈ colourComplex R (fun x => decide (label x = i))
    rw [last_val s hs]
    refine ⟨(trace_lands s.val s.property).1, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact decide_eq_true hbi
    · exact s.property.2 x (trace_le _ hx)

private theorem cone_relative_fence {A R C M : Complex V} (d : SimplexGate R C)
    (hM : M ≤ A) (gateM : d.gate ∈ M) (a : V) (cone : ∀ s ∈ M, insert a s ∈ M)
    (label : V → Fin 2) (i : Fin 2)
    (inCone : ∀ s ∈ colourFaces A C label i, s.val ∈ M)
    {b : V} (hb : b ∈ d.gate) (hbi : label b = i) :
    RelativeOrderFence (colourFaces A C label i) (colourFaces A R label i) := by
  refine cone_relative_fence_on d.gate d.shared_subset hM a cone label i inCone hbi ?_
  intro s _
  have sub : insert b (s.val ∩ d.gate) ⊆ d.gate :=
    Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩
  have ne : (insert b (s.val ∩ d.gate)).Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  exact ⟨(R.isRelLowerSet_faces d.old_mem).2 sub ne, (M.isRelLowerSet_faces gateM).2 sub ne⟩

private def oppositeColour (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem oppositeColour_ne (i : Fin 2) : oppositeColour i ≠ i := by
  by_cases hi : i = 0
  · subst i
    change (if (0 : Fin 2) = 0 then (1 : Fin 2) else 0) ≠ 0
    rw [ite_eq_left rfl]
    intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    exact Nat.one_ne_zero hv
  · simpa only [oppositeColour, ite_eq_right hi] using Ne.symm hi

/-- Preserve the seed on the gate. If the two outside vertices cannot be made
bichromatic, they both belong to the gate and a free ridge vertex takes their colour. -/
private theorem choose_two_facet_colours {gate ridge : Finset V} {x y : V}
    (hcard : gate.card < ridge.card + 2)
    (hx : x ∉ ridge) (hy : y ∉ ridge) (hxy : x ≠ y) (seed : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ z ∈ gate, label z = seed z) ∧
      (label x ≠ label y ∨
        (x ∈ gate ∧ y ∈ gate ∧ ∃ r ∈ ridge, label r = label x)) := by
  classical
  have change_one {u v : V} (hu : u ∉ gate) (huv : u ≠ v) :
      ∃ label : V → Fin 2, (∀ z ∈ gate, label z = seed z) ∧ label u ≠ label v := by
    let label (z : V) := if z = u then oppositeColour (seed v) else seed z
    refine ⟨label, fun z hz => ite_eq_right (fun e : z = u => hu (e ▸ hz)), ?_⟩
    have label_u : label u = oppositeColour (seed v) := ite_eq_left rfl
    have label_v : label v = seed v := ite_eq_right huv.symm
    rw [label_u, label_v]
    exact oppositeColour_ne (seed v)
  by_cases hxG : x ∈ gate
  · by_cases hyG : y ∈ gate
    · by_cases different : seed x ≠ seed y
      · exact ⟨seed, fun _ _ => rfl, Or.inl different⟩
      · have free : ¬ ridge ⊆ gate := by
          intro sub
          have count : (insert x (insert y ridge)).card ≤ gate.card :=
            Finset.card_le_card
              (Finset.insert_subset_iff.mpr
                ⟨hxG, Finset.insert_subset_iff.mpr ⟨hyG, sub⟩⟩)
          have hx' : x ∉ insert y ridge := fun h => (Finset.mem_insert.mp h).elim hxy hx
          rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy] at count
          exact (not_le_of_gt hcard) (by simpa only [Nat.add_assoc] using count)
        obtain ⟨r, hr, hrG⟩ := Finset.not_subset.mp free
        let label (z : V) := if z = r then seed x else seed z
        have agree (z : V) (hz : z ∈ gate) : label z = seed z :=
          ite_eq_right (fun e : z = r => hrG (e ▸ hz))
        refine ⟨label, agree, Or.inr ⟨hxG, hyG, r, hr, ?_⟩⟩
        exact (show label r = seed x from ite_eq_left rfl).trans (agree x hxG).symm
    · obtain ⟨label, agree, different⟩ := change_one hyG hxy.symm
      exact ⟨label, agree, Or.inl different.symm⟩
  · obtain ⟨label, agree, different⟩ := change_one hxG hxy
    exact ⟨label, agree, Or.inl different⟩

private theorem mem_two_facet_interface {R C : Complex V} {s ridge : Finset V} {x y : V}
    (hx : x ∉ ridge) (hy : y ∉ ridge) (hxy : x ≠ y)
    (interface : R ⊓ C = simplex (insert x ridge) ⊔ simplex (insert y ridge)) :
    s ∈ R ⊓ C ↔ s.Nonempty ∧ s ⊆ insert x (insert y ridge) ∧ ¬ (x ∈ s ∧ y ∈ s) := by
  rw [interface]
  change ((s.Nonempty ∧ s ⊆ insert x ridge) ∨ (s.Nonempty ∧ s ⊆ insert y ridge)) ↔ _
  constructor
  · rintro (⟨hs, sub⟩ | ⟨hs, sub⟩)
    · refine ⟨hs, sub.trans (Finset.insert_subset_insert x
        (fun _ hz => Finset.mem_insert_of_mem hz)), fun h => ?_⟩
      exact hy ((Finset.mem_insert.mp (sub h.2)).resolve_left hxy.symm)
    · refine ⟨hs, sub.trans (fun _ hz => Finset.mem_insert_of_mem hz), fun h => ?_⟩
      exact hx ((Finset.mem_insert.mp (sub h.1)).resolve_left hxy)
  · rintro ⟨hs, sub, pair⟩
    by_cases hxs : x ∈ s
    · refine Or.inl ⟨hs, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp (sub hz) with hzx | hz'
      · exact Finset.mem_insert.mpr (Or.inl hzx)
      · rcases Finset.mem_insert.mp hz' with hzy | hzr
        · exact (pair ⟨hxs, hzy ▸ hz⟩).elim
        · exact Finset.mem_insert_of_mem hzr
    · exact Or.inr ⟨hs, fun _ hz =>
        (Finset.mem_insert.mp (sub hz)).resolve_left (fun e => hxs (e ▸ hz))⟩

/-- A seed on a face smaller than the union of the two facet supports extends
so that each nonempty colour trace has an apex. Adjoining that apex to the
restriction of any new monochromatic face gives a face of the interface,
including when the restriction is empty. -/
theorem exists_two_facet_trace_colouring {R C : PreAbstractSimplicialComplex V}
    {gate ridge : Finset V} {x y : V} (gateR : gate ∈ R)
    (hcard : gate.card < ridge.card + 2) (hx : x ∉ ridge) (hy : y ∉ ridge) (hxy : x ≠ y)
    (interface : R ⊓ C = simplex (insert x ridge) ⊔ simplex (insert y ridge))
    (seed : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ z ∈ gate, label z = seed z) ∧
      ∀ i : Fin 2, (∃ b ∈ insert x (insert y ridge), label b = i) →
        ∃ b ∈ insert x (insert y ridge), label b = i ∧
          ∀ s ∈ C, (∀ z ∈ s, label z = i) →
            insert b (s ∩ insert x (insert y ridge)) ∈ R ⊓ C := by
  classical
  obtain ⟨label, agree, choice⟩ := choose_two_facet_colours hcard hx hy hxy seed
  let support := insert x (insert y ridge)
  refine ⟨label, agree, ?_⟩
  intro i present
  obtain ⟨b, hb, hbi, ridge_if_both⟩ :
      ∃ b ∈ support, label b = i ∧ (label x = i ∧ label y = i → b ∈ ridge) := by
    by_cases both : label x = i ∧ label y = i
    · rcases choice with different | ⟨_, _, r, hr, hri⟩
      · exact (different (both.1.trans both.2.symm)).elim
      · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr),
          hri.trans both.1, fun _ => hr⟩
    · obtain ⟨b, hb, hbi⟩ := present
      exact ⟨b, hb, hbi, fun h => (both h).elim⟩
  refine ⟨b, hb, hbi, fun s hs mono => ?_⟩
  let t := insert b (s ∩ support)
  have t_mono (z : V) (hz : z ∈ t) : label z = i := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hbi
    · exact mono z (Finset.mem_inter.mp hz).1
  apply (mem_two_facet_interface hx hy hxy interface).mpr
  refine ⟨⟨b, Finset.mem_insert_self _ _⟩,
    Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩, ?_⟩
  rintro ⟨hxt, hyt⟩
  have both := And.intro (t_mono x hxt) (t_mono y hyt)
  rcases choice with different | ⟨hxG, hyG, _⟩
  · exact different (both.1.trans both.2.symm)
  · have hbr : b ∈ ridge := ridge_if_both both
    have hxs : x ∈ s := (Finset.mem_inter.mp
      ((Finset.mem_insert.mp hxt).resolve_left (fun e => hx (e.symm ▸ hbr)))).1
    have hys : y ∈ s := (Finset.mem_inter.mp
      ((Finset.mem_insert.mp hyt).resolve_left (fun e => hy (e.symm ▸ hbr)))).1
    let edge : Finset V := {x, y}
    have edge_ne : edge.Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
    have edge_sub {u : Finset V} (hxu : x ∈ u) (hyu : y ∈ u) : edge ⊆ u :=
      Finset.insert_subset_iff.mpr ⟨hxu, Finset.singleton_subset_iff.mpr hyu⟩
    have edge_mem : edge ∈ R ⊓ C :=
      ⟨(R.isRelLowerSet_faces gateR).2 (edge_sub hxG hyG) edge_ne,
        (C.isRelLowerSet_faces hs).2 (edge_sub hxs hys) edge_ne⟩
    have excluded := (mem_two_facet_interface hx hy hxy interface).mp edge_mem
    exact excluded.2.2 ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Extend the retained labelling across a cone with one missing edge.
Both monochromatic regions of the new piece lie in the main cone. -/
theorem ConeWithEdge.extend_colours {A R C : PreAbstractSimplicialComplex V}
    (d : SimplexGate R C) (w : ConeWithEdge C d.gate) (old : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ x, ({x} : Finset V) ∈ R → label x = old x) ∧
      ∀ i : Fin 2, ∀ s ∈ colourFaces A C label i, s.val ∈ w.main := by
  classical
  obtain ⟨u, v, huv, hedge⟩ := Finset.card_eq_two.mp w.edge_card
  have u_not_or_v_not : u ∉ d.gate ∨ v ∉ d.gate := by
    by_cases hu : u ∈ d.gate
    · refine Or.inr (fun hv => w.edge_missing ?_)
      have hsub : w.edge ⊆ d.gate := by
        rw [hedge, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hu, hv⟩
      exact (w.main.isRelLowerSet_faces w.gate_mem).2 hsub (C.isRelLowerSet_faces w.edge_mem).1
    · exact Or.inl hu
  obtain ⟨x, y, hxy, hedge', hxgate⟩ :
      ∃ x y, x ≠ y ∧ w.edge = ({x, y} : Finset V) ∧ x ∉ d.gate := by
    rcases u_not_or_v_not with hu | hv
    · exact ⟨u, v, huv, hedge, hu⟩
    · exact ⟨v, u, huv.symm, hedge.trans (Finset.pair_comm u v), hv⟩
  have hxC : ({x} : Finset V) ∈ C :=
    singleton_mem w.edge_mem (hedge'.symm ▸ Finset.mem_insert_self x ({y} : Finset V))
  have hxR : ({x} : Finset V) ∉ R := fun hx => hxgate (d.shared x hx hxC)
  let label (z : V) := if z = x then oppositeColour (old y) else old z
  refine ⟨label, ?_, ?_⟩
  · intro z hz
    have hzx : z ≠ x := fun eq => hxR (eq ▸ hz)
    exact ite_eq_right hzx
  · intro i s hs
    by_contra hsM
    have he := w.outside s.val hs.1 hsM
    rw [hedge'] at he
    have hx : label x = i := of_decide_eq_true (hs.2 x (he (Finset.mem_insert_self _ _)))
    have hy : label y = i :=
      of_decide_eq_true (hs.2 y (he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hlabelx : label x = oppositeColour (old y) := ite_eq_left rfl
    have hlabely : label y = old y := ite_eq_right hxy.symm
    exact oppositeColour_ne (old y) (hlabelx.symm.trans (hx.trans (hy.symm.trans hlabely)))

/-- Extend any binary colouring of the prescribed face across two cones
with a two-facet interface. Each colour has an ambient categorical fence,
and a colour present on the prescribed face has a fence into its trace
there, fixing it pointwise. The four-vertex ridge and five-vertex prescribed
face satisfy the stated cardinal bound. -/
theorem two_cones_extend_colours {R C : PreAbstractSimplicialComplex V}
    {gate ridge : Finset V} {x y a c : V}
    (gateR : gate ∈ R) (hcard : gate.card < ridge.card + 2)
    (hx : x ∉ ridge) (hy : y ∉ ridge) (hxy : x ≠ y)
    (interface : R ⊓ C = simplex (insert x ridge) ⊔ simplex (insert y ridge))
    (coneR : ∀ s ∈ R, insert a s ∈ R) (coneC : ∀ s ∈ C, insert c s ∈ C)
    (seed : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ z ∈ gate, label z = seed z) ∧
      ∀ i : Fin 2,
        ((∃ b ∈ gate, label b = i) →
          RelativeOrderFence (colourFaces (R ⊔ C) (R ⊔ C) label i)
            (colourFaces (R ⊔ C) (simplex gate) label i)) ∧
        Categorical (colourFaces (R ⊔ C) (R ⊔ C) label i) := by
  classical
  obtain ⟨label, agree, trace⟩ := exists_two_facet_trace_colouring gateR hcard hx hy hxy
    interface seed
  let A := R ⊔ C
  have hR : R ≤ A := le_sup_left
  have hC : C ≤ A := le_sup_right
  have shared {s : Finset V} (hsR : s ∈ R) (hsC : s ∈ C) : s ⊆ insert x (insert y ridge) :=
    ((mem_two_facet_interface hx hy hxy interface).mp ⟨hsR, hsC⟩).2.1
  have common : ({x} : Finset V) ∈ R ⊓ C :=
    (mem_two_facet_interface hx hy hxy interface).mpr
      ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
        fun h => hxy (Finset.mem_singleton.mp h.2).symm⟩
  have tipR : ({a} : Finset V) ∈ R :=
    singleton_mem (coneR _ gateR) (Finset.mem_insert_self _ _)
  have tipC : ({c} : Finset V) ∈ C :=
    singleton_mem (coneC _ common.2) (Finset.mem_insert_self _ _)
  let p : Face A := ⟨{x}, hR common.1⟩
  have reach {M : Complex V} (hM : M ≤ A) {d : V} (tip : ({d} : Finset V) ∈ M)
      (cone : ∀ s ∈ M, insert d s ∈ M) {s : Face A}
      (hs : s.val ∈ M) (hp : p.val ∈ M) : EqvGen (· ≤ ·) s p := by
    obtain ⟨q, path⟩ := categorical_in_cone (D := facesIn A M) hM d tip cone (fun _ h => h)
    have go (t : facesIn A M) : EqvGen (· ≤ ·) t.val q :=
      map_fence (fun f : facesIn A M →o Face A => f t)
        (fun _ _ h => .rel _ _ (OrderHom.le_def.mp h t)) path
    exact .trans _ _ _ (go ⟨s, hs⟩) (.symm _ _ (go ⟨p, hp⟩))
  have to_common (s : Face A) : EqvGen (· ≤ ·) s p := by
    rcases (show s.val ∈ R ∨ s.val ∈ C from s.property) with hs | hs
    · exact reach hR tipR coneR hs common.1
    · exact reach hC tipC coneC hs common.2
  have connected (s t : Face A) : EqvGen (· ≤ ·) s t :=
    .trans _ _ _ (to_common s) (.symm _ _ (to_common t))
  let simplexGate : SimplexGate (simplex gate) R :=
    ⟨gate, ⟨(R.isRelLowerSet_faces gateR).1, le_rfl⟩, gateR,
      fun _ h _ => Finset.singleton_subset_iff.mp h.2⟩
  refine ⟨label, agree, ?_⟩
  intro i
  let D := colourFaces A R label i
  let N := colourFaces A C label i
  let E := colourFaces A (simplex gate) label i
  have lowerD : IsLowerSet D := colourFaces_lower _ _ _ _
  have lowerN : IsLowerSet N := colourFaces_lower _ _ _ _
  have sub : E ⊆ D := by
    intro s hs
    have h : s.val ∈ simplex gate := hs.1
    exact ⟨(R.isRelLowerSet_faces gateR).2 h.2 h.1, hs.2⟩
  have catD : Categorical D := categorical_in_cone hR a tipR coneR (fun _ hs => hs.1)
  have catN : Categorical N := categorical_in_cone hC c tipC coneC (fun _ hs => hs.1)
  have finish {b : V} (hb : b ∈ gate) (hbi : label b = i)
      (move : RelativeOrderFence N D) : RelativeOrderFence (D ∪ N) E :=
    trans_fence sub (relative_union_of_relative lowerD lowerN move)
      (cone_relative_fence simplexGate hR simplexGate.new_mem a coneR label i
        (fun _ hs => hs.1) (show b ∈ simplexGate.gate from hb) hbi)
  change ((∃ b ∈ gate, label b = i) →
    RelativeOrderFence (colourFaces A (R ⊔ C) label i) E) ∧
    Categorical (colourFaces A (R ⊔ C) label i)
  rw [colourFaces_sup]
  by_cases present : ∃ b ∈ insert x (insert y ridge), label b = i
  · obtain ⟨b, _, hbi, apex⟩ := trace i present
    have move : RelativeOrderFence N D := by
      refine cone_relative_fence_on (insert x (insert y ridge)) shared
        hC c coneC label i (fun _ hs => hs.1) hbi ?_
      intro s hs
      exact apex _ hs.1 (fun z hz => of_decide_eq_true (hs.2 z hz))
    refine ⟨?_, categorical_union_of_relative lowerD lowerN catD move⟩
    rintro ⟨d, hd, hdi⟩
    exact finish hd hdi move
  · have apart : Disjoint D N := by
      apply Set.disjoint_left.mpr
      intro s hsD hsN
      obtain ⟨z, hz⟩ := (A.isRelLowerSet_faces s.property).1
      exact present ⟨z, shared hsD.1 hsN.1 hz, of_decide_eq_true (hsD.2 z hz)⟩
    refine ⟨?_, categorical_union_of_disjoint_lower lowerD lowerN apart connected catD catN⟩
    rintro ⟨b, hb, hbi⟩
    let anchor : Face A := ⟨{b}, hR (singleton_mem gateR hb)⟩
    have hanchor : anchor ∈ D := by
      refine ⟨singleton_mem gateR hb, ?_⟩
      intro z hz
      exact decide_eq_true ((congrArg label (Finset.mem_singleton.mp hz)).trans hbi)
    exact finish hb hbi (relative_of_disjoint apart catN hanchor connected)

private theorem attachment_extend {A R C : Complex V} (d : Attachment R C)
    (hC : C ≤ A) (connected : ∀ x y : Face A, EqvGen (· ≤ ·) x y)
    (old : V → Fin 2) (prev : ∀ i, Categorical (colourFaces A R old i)) :
    ∃ label : V → Fin 2, (∀ x, ({x} : Finset V) ∈ R → label x = old x) ∧
      ∀ i, Categorical (colourFaces A (R ⊔ C) label i) := by
  have finish (label : V → Fin 2) (agree : ∀ x, ({x} : Finset V) ∈ R → label x = old x)
      (i : Fin 2)
      (localPath : RelativeOrderFence (colourFaces A C label i) (colourFaces A R label i) ∨
        (Disjoint (colourFaces A R label i) (colourFaces A C label i) ∧
          Categorical (colourFaces A C label i))) :
      Categorical (colourFaces A (R ⊔ C) label i) := by
    have oldCat : Categorical (colourFaces A R label i) := by
      rw [colourFaces_congr (A := A) agree i]
      exact prev i
    rw [colourFaces_sup]
    rcases localPath with relative | ⟨apart, newCat⟩
    · exact categorical_union_of_relative (colourFaces_lower _ _ _ _) (colourFaces_lower _ _ _ _)
        oldCat relative
    · exact categorical_union_of_disjoint_lower (colourFaces_lower _ _ _ _)
        (colourFaces_lower _ _ _ _) apart connected oldCat newCat
  rcases d.witness with ⟨⟨f⟩⟩ | ⟨⟨w⟩⟩
  · obtain ⟨label, agree, paths⟩ := f.extend_colours d.gate hC old
    exact ⟨label, agree, fun i => finish label agree i (Or.inl (paths i))⟩
  · obtain ⟨label, agree, inCone⟩ := w.extend_colours (A := A) d.gate old
    have hM : w.main ≤ A := w.main_le.trans hC
    refine ⟨label, agree, fun i => finish label agree i ?_⟩
    by_cases trace : ∃ b ∈ d.gate.gate, label b = i
    · obtain ⟨b, hb, hbi⟩ := trace
      exact Or.inl (cone_relative_fence d.gate hM w.gate_mem w.apex w.cone label i
        (inCone i) hb hbi)
    · have tip : ({w.apex} : Finset V) ∈ w.main :=
        singleton_mem (w.cone _ w.gate_mem) (Finset.mem_insert_self _ _)
      refine Or.inr ⟨?_, categorical_in_cone hM w.apex tip w.cone (inCone i)⟩
      apply Set.disjoint_left.mpr
      intro s hsR hsC
      obtain ⟨x, hx⟩ := (A.isRelLowerSet_faces s.property).1
      exact trace ⟨x, d.gate.shared_subset hsR.1 hsC.1 hx, of_decide_eq_true (hsR.2 x hx)⟩

/-- A finite sequence of simplex attachments extends any colouring of the initial
simplex to two induced subcomplexes categorical in the final face poset.
The first piece can be the root block, attached to its chosen initial facet. -/
theorem categorical_colours_of_rooted_attachments
    (K C : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (root : Finset V) (root_ne : root.Nonempty) (root_eq : K 0 = simplex root)
    (step : ∀ j < n, Attachment (K j) (C j))
    (union_eq : ∀ j < n, K (j + 1) = K j ⊔ C j)
    (connected : ∀ x y : Face (K n), EqvGen (· ≤ ·) x y)
    (seed : V → Fin 2) :
    ∃ label : V → Fin 2, (∀ x ∈ root, label x = seed x) ∧
      ∀ i : Fin 2, Categorical (colourFaces (K n) (K n) label i) := by
  have root_le : ∀ j ≤ n, K 0 ≤ K j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      have hstep : K j ≤ K (j + 1) := by
        rw [union_eq j hjn]
        exact le_sup_left
      exact (ih hjn.le).trans hstep
  have contract : ∀ j ≤ n, K j ≤ K n →
      ∃ label : V → Fin 2, (∀ x ∈ root, label x = seed x) ∧
        ∀ i : Fin 2, Categorical (colourFaces (K n) (K j) label i) := by
    intro j hj
    induction j with
    | zero =>
      intro hKA
      have root_mem : root ∈ K 0 := by
        rw [root_eq]
        exact ⟨root_ne, le_rfl⟩
      let p : Face (K n) := ⟨root, hKA root_mem⟩
      refine ⟨seed, fun _ _ => rfl, fun i => ⟨p, .rel _ _ ?_⟩⟩
      intro s
      let face := s.val.val
      have hs : face ∈ K 0 := s.property.1
      have hroot : face ∈ simplex root := root_eq ▸ hs
      exact hroot.2
    | succ j ih =>
      intro hKA
      have hjn : j < n := Nat.lt_of_succ_le hj
      have hUnion : K j ⊔ C j ≤ K n := by
        rw [← union_eq j hjn]
        exact hKA
      obtain ⟨old, hagree, prev⟩ := ih hjn.le (le_sup_left.trans hUnion)
      obtain ⟨label, agree, next⟩ :=
        attachment_extend (step j hjn) (le_sup_right.trans hUnion) connected old prev
      refine ⟨label, ?_, ?_⟩
      · intro x hx
        have hx0 : ({x} : Finset V) ∈ K 0 := by
          rw [root_eq]
          exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
        exact (agree x (root_le j hjn.le hx0)).trans (hagree x hx)
      · rw [union_eq j hjn]
        exact next
  exact contract n le_rfl le_rfl

/-- Categorical induced colour regions give a lower two-cover after one
ordinary subdivision of the face poset. -/
theorem has_categorical_cover_of_colour_fences {K : PreAbstractSimplicialComplex V}
    [Finite (Face K)] (label : V → Fin 2)
    (contract : ∀ i : Fin 2, Categorical (colourFaces K K label i)) :
    HasCategoricalCover (NonemptyFiniteChains (Face K)) 2 := by
  let p (i : Fin 2) (x : V) : Bool := decide (label x = i)
  refine ⟨fun i => flags (K := K) (p i), ?_, ?_⟩
  · intro i
    refine ⟨fun _ _ hab hs a ha => hs a (hab ha), ?_⟩
    let D := colourFaces K K label i
    let toRegion : Face (colourComplex K (p i)) →o D :=
      ⟨fun s => ⟨⟨s.val, s.property.1⟩, s.property⟩, fun _ _ h => h⟩
    let r : meeting (K := K) (p i) →o D := toRegion.comp (cut (K := K) (p i))
    let incl : D →o Face K := (OrderEmbedding.subtype D).toOrderHom
    have start : incl.comp r ≤ (OrderEmbedding.subtype (meeting (K := K) (p i))).toOrderHom := by
      intro s
      change (cut (K := K) (p i) s).val ⊆ s.val.val
      unfold cut
      exact Finset.filter_subset _ _
    have meets : Categorical (meeting (K := K) (p i)) :=
      categorical_of_endpoint (.symm _ _ (.rel _ _ start)) (fun s => (r s).property) (contract i)
    apply categorical_of_meeting meets
    intro s
    obtain ⟨a, ha⟩ := s.val.nonempty
    exact ⟨a, ha, s.property a ha⟩
  · intro s
    obtain ⟨a, ha⟩ := s.nonempty
    obtain ⟨m, _, hm⟩ := Finite.exists_le_minimal (p := fun f : Face K => f ∈ s.finset) ha
    have least (f : Face K) (hf : f ∈ s.finset) : m ≤ f :=
      (s.comparable ⟨m, hm.1⟩ ⟨f, hf⟩).elim id (hm.2 hf)
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces m.property).1
    exact ⟨label x, fun f hf => ⟨x, least f hf hx, decide_eq_true rfl⟩⟩

/-- Rooted attachments with either local witness admit a categorical lower
two-cover at one ordinary subdivision depth, in the unreduced convention. -/
theorem has_categorical_cover_of_rooted_attachments
    (K C : ℕ → PreAbstractSimplicialComplex V) (n : ℕ) [Finite (Face (K n))]
    (root : Finset V) (root_ne : root.Nonempty) (root_eq : K 0 = simplex root)
    (step : ∀ j < n, Attachment (K j) (C j))
    (union_eq : ∀ j < n, K (j + 1) = K j ⊔ C j)
    (connected : ∀ x y : Face (K n), EqvGen (· ≤ ·) x y) :
    HasCategoricalCover (NonemptyFiniteChains (Face (K n))) 2 := by
  obtain ⟨label, _, contract⟩ :=
    categorical_colours_of_rooted_attachments K C n root root_ne root_eq step union_eq
      connected (fun _ => 0)
  exact has_categorical_cover_of_colour_fences label contract

end

end D5.S3.Topology.StableCategory.RootedColourCover
