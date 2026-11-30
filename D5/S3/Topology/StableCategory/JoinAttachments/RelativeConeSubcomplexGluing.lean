/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subcomplex and complement fences give a depth-two cover of the relative cone. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase

/-! A lower two-cover on the second ordinary subdivision of the literal
relative cone, obtained from fences on two subcones and the old complement. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSubcomplexGluing

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (AugmentedFace Fresh cone)
open RelativeDerivedContiguity (relativeDerived)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open RelativeConeFacePartition
open RelativeConeNestedCarriers
open D5.S3.Topology.SubdivisionCategoricalCover (hasCategoricalCover_double_subdivision)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen ReflTransGen)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private categorical_of_endpoint from D5.S3.Topology.StableCategory.MovingAnchorMixedCone

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

variable {V : Type} {G C J : PreAbstractSimplicialComplex V} {o : V}

local instance {J : PreAbstractSimplicialComplex V} : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

/-- The nonempty old faces absent from the subcomplex. -/
abbrev OldComplement (G J : PreAbstractSimplicialComplex V) :=
  {s : Face J // s.val ∉ G}

def complementInclusion (G J : PreAbstractSimplicialComplex V) :
    OldComplement G J →o Face J :=
  (OrderEmbedding.subtype _).toOrderHom

private def Outside (G : PreAbstractSimplicialComplex V) (s : AugFace J) : Prop :=
  ¬ AugmentedFace G s.val

private theorem outside_mono (G : PreAbstractSimplicialComplex V) {s t : AugFace J}
    (h : s ≤ t) (hs : Outside G s) : Outside G t :=
  fun ht => hs (by
    rcases ht with h0 | hG
    · exact Or.inl (Finset.subset_empty.mp (h0 ▸ h))
    · by_cases h0 : s.val = ∅
      · exact Or.inl h0
      · exact Or.inr ((G.isRelLowerSet_faces hG).2 h (Finset.nonempty_iff_ne_empty.mpr h0)))

private theorem not_outside_bot (G : PreAbstractSimplicialComplex V) :
    ¬ Outside G (⊥ : AugFace J) := fun h => h (Or.inl rfl)

private def outsideFace (s : AugFace J) (hs : Outside G s) : OldComplement G J :=
  ⟨⟨s.val, s.property.resolve_left (fun h => hs (Or.inl h))⟩,
    fun h => hs (Or.inr h)⟩

private def extend (f : OldComplement G J →o Face J) : AugFace J →o AugFace J where
  toFun s := if h : Outside G s then ⟨(f (outsideFace s h)).val, Or.inr (f _).property⟩ else ⊥
  monotone' s t h := by
    by_cases hs : Outside G s
    · have ht := outside_mono G h hs
      dsimp only
      rw [dite_eq_left hs, dite_eq_left ht]
      exact f.monotone (show outsideFace s hs ≤ outsideFace t ht from h)
    · dsimp only
      rw [dite_eq_right hs]
      exact bot_le

private theorem extend_mono {f g : OldComplement G J →o Face J} (h : f ≤ g) :
    extend f ≤ extend g := by
  intro s
  by_cases hs : Outside G s
  · change (if h : Outside G s then _ else ⊥) ≤ (if h : Outside G s then _ else ⊥)
    rw [dite_eq_left hs, dite_eq_left hs]
    exact h (outsideFace s hs)
  · change (if h : Outside G s then _ else ⊥) ≤ (if h : Outside G s then _ else ⊥)
    rw [dite_eq_right hs, dite_eq_right hs]

private def Subcone (B : PreAbstractSimplicialComplex V) : Set (ConeFace (AugFace J)) :=
  {x | AugmentedFace B (old x).val ∧ ∀ s ∈ flag x, AugmentedFace B s.val}

private def CutRange (G J : PreAbstractSimplicialComplex V) : Set (ConeFace (AugFace J)) :=
  {x | old x ≠ ⊥ → Outside G (old x)}

private def cut (G J : PreAbstractSimplicialComplex V) :
    ↥((Subcone (J := J) G)ᶜ) →o CutRange G J where
  toFun x := by
    let s := extend (complementInclusion G J) (old x.val)
    let F := (flag x.val).filter (fun a => a = ⊥ ∨ Outside G a)
    have hs (h : Outside G (old x.val)) : s = old x.val := by
      exact dite_eq_left h
    refine ⟨⟨(s, F), ?_, x.val.property.2.1.mono (Finset.filter_subset _ _), ?_⟩, ?_⟩
    · by_cases h : Outside G (old x.val)
      · refine Or.inl (fun hb => not_outside_bot (J := J) G ?_)
        change s = ⊥ at hb
        rwa [← (hs h).symm.trans hb]
      · right
        have ex : ¬ ∀ a ∈ flag x.val, AugmentedFace G a.val :=
          fun hF => x.property ⟨not_not.mp h, hF⟩
        push Not at ex
        obtain ⟨a, ha, hout⟩ := ex
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inr hout⟩⟩
    · intro a ha
      by_cases h : Outside G (old x.val)
      · exact (hs h).symm ▸ x.val.property.2.2 a (Finset.mem_filter.mp ha).1
      · have he : s = ⊥ := dite_eq_right h
        rw [he]
        exact bot_le
    · change s ≠ ⊥ → Outside G s
      intro hne
      by_cases h : Outside G (old x.val)
      · rwa [hs h]
      · exact (hne (show s = ⊥ from dite_eq_right h)).elim
  monotone' x y h := ⟨(extend (complementInclusion G J)).monotone h.1,
    Finset.filter_subset_filter _ h.2⟩

private theorem cut_le (x : ↥((Subcone (J := J) G)ᶜ)) : (cut G J x).val ≤ x.val := by
  refine ⟨?_, Finset.filter_subset _ _⟩
  change extend (complementInclusion G J) (old x.val) ≤ old x.val
  by_cases h : Outside G (old x.val)
  · exact le_of_eq (dite_eq_left h)
  · rw [show extend (complementInclusion G J) (old x.val) = ⊥ from dite_eq_right h]
    exact bot_le

private def liftRow (f : OldComplement G J →o Face J) : LabelRow (CutRange G J) :=
  ⟨extend f, by
    intro x hx he
    have he' := congrArg (fun a : AugFace J => a.val) he
    rw [show extend f (old x.val) =
      ⟨(f (outsideFace _ (x.property hx))).val, Or.inr (f _).property⟩
      from dite_eq_left (x.property hx)] at he'
    exact (J.isRelLowerSet_faces (f (outsideFace _ (x.property hx))).property).1.ne_empty he'⟩

variable [Fintype V]

private theorem complementary_region (hC : Categorical (Subcone (J := J) C))
    (f : OldComplement G J →o Face J)
    (hf : EqvGen (· ≤ ·) (complementInclusion G J) f)
    (lands : ∀ s, (f s).val ∈ C) :
    Categorical (Subcone (J := J) G)ᶜ := by
  let inclu : CutRange G J →o ConeFace (AugFace J) := (OrderEmbedding.subtype _).toOrderHom
  let start : CutRange G J →o ConeFace (AugFace J) :=
    diagonal (liftRow (complementInclusion G J))
  have hstart : start.comp (cut G J) ≤ inclu.comp (cut G J) := by
    intro x
    have hlabel (a : AugFace J) : extend (complementInclusion G J) a ≤ a := by
      by_cases h : Outside G a
      · exact le_of_eq (dite_eq_left h)
      · rw [show extend (complementInclusion G J) a = ⊥ from dite_eq_right h]
        exact bot_le
    refine ⟨hlabel _, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    change extend (complementInclusion G J) b ∈
      (flag x.val).filter (fun a => a = ⊥ ∨ Outside G a)
    rcases (Finset.mem_filter.mp hb).2 with h | h
    · subst b
      rw [show extend (complementInclusion G J) (⊥ : AugFace J) = ⊥
        from dite_eq_right (not_outside_bot G)]
      exact hb
    · rw [show extend (complementInclusion G J) b = b from dite_eq_left h]
      exact hb
  have back : inclu.comp (cut G J) ≤
      (OrderEmbedding.subtype (Subcone (J := J) G)ᶜ).toOrderHom := cut_le
  have mapRows {a b : OldComplement G J →o Face J} (p : EqvGen (· ≤ ·) a b) :
      EqvGen (fun a b : LabelRow (CutRange G J) => a.hom ≤ b.hom)
        (liftRow a) (liftRow b) := by
    induction p with
    | rel _ _ h => exact .rel _ _ (extend_mono h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have lifted : EqvGen (· ≤ ·) start (diagonal (liftRow f)) :=
    diagonal_fence (fun s : AugFace J => s.val.card) (fun _ _ h => Finset.card_lt_card h)
      (Fintype.card V) (fun s => Finset.card_le_univ s.val)
      (mapRows hf)
  have path : EqvGen (· ≤ ·) (start.comp (cut G J)) ((diagonal (liftRow f)).comp (cut G J)) :=
    map_fence (fun m => m.comp (cut G J)) (fun _ _ h => .rel _ _ (fun x => OrderHom.le_def.mp h (cut G J x))) lifted
  have hland (a : AugFace J) : AugmentedFace C (extend f a).val := by
    by_cases h : Outside G a
    · rw [show extend f a = ⟨(f (outsideFace a h)).val, Or.inr (f _).property⟩ from dite_eq_left h]
      exact Or.inr (lands _)
    · rw [show extend f a = ⊥ from dite_eq_right h]
      exact Or.inl rfl
  apply categorical_of_endpoint
    (.trans _ _ _ (.symm _ _ (.rel _ _ (hstart.trans back))) path) _ hC
  intro x
  refine ⟨hland _, ?_⟩
  intro a ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  exact hland b

private theorem categorical_preimage {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {T : Set Q} (hT : Categorical T) :
    Categorical (e ⁻¹' T) := by
  obtain ⟨p, hp⟩ := hT
  let into : (e ⁻¹' T) →o T := ⟨fun x => ⟨e x.val, x.property⟩, fun _ _ h => e.monotone h⟩
  let move (m : T →o Q) := e.symm.toOrderEmbedding.toOrderHom.comp (m.comp into)
  refine ⟨e.symm p, ?_⟩
  have first : move (OrderEmbedding.subtype T).toOrderHom =
      (OrderEmbedding.subtype (e ⁻¹' T)).toOrderHom := by
    ext x
    exact e.symm_apply_apply x.val
  rw [← first]
  exact map_fence move (fun _ _ h =>
    .rel _ _ (fun x => e.symm.monotone (OrderHom.le_def.mp h (into x)))) hp

private theorem subcone_iff (fresh : Fresh o J) (B : PreAbstractSimplicialComplex V)
    (x : Face (relativeDerived (cone o J) J)) :
    coneFaceIso fresh x ∈ Subcone (J := J) B ↔ x.val ∈ embeddedSubcone B J o := by
  change (AugmentedFace B x.val.toLeft ∧
    ∀ a ∈ x.val.toRight.map (exteriorIso fresh).toEquiv.toEmbedding, AugmentedFace B a.val) ↔
    x.val ∈ embeddedSubcone B J o
  constructor
  · rintro ⟨hold, hflag⟩
    exact ⟨x.property, hold, fun p hp =>
      hflag (exteriorIso fresh p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  · intro h
    refine ⟨h.2.1, ?_⟩
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
    exact h.2.2 p hp

/-- A fence on the old complement can be combined with categorical embedded
subcones. The resulting lower two-cover is at ordinary depth two. -/
theorem two_cover_of_subcomplex_complement
    (fresh : Fresh o J)
    (hG : Categorical {x : Face (relativeDerived (cone o J) J) | x.val ∈ embeddedSubcone G J o})
    (hC : Categorical {x : Face (relativeDerived (cone o J) J) | x.val ∈ embeddedSubcone C J o})
    (f : OldComplement G J →o Face J)
    (hf : EqvGen (· ≤ ·) (complementInclusion G J) f)
    (lands : ∀ s, (f s).val ∈ C) :
    HasCategoricalCover
      (NonemptyFiniteChains (NonemptyFiniteChains (Face (relativeDerived (cone o J) J)))) 2 := by
  let e := coneFaceIso fresh
  let T := Subcone (J := J) G
  have hC' : Categorical (Subcone (J := J) C) := by
    have he : e.symm ⁻¹' {x : Face (relativeDerived (cone o J) J) |
        x.val ∈ embeddedSubcone C J o} = Subcone (J := J) C := by
      ext x
      exact (subcone_iff fresh C (e.symm x)).symm.trans
        (by change e (e.symm x) ∈ Subcone (J := J) C ↔ _; rw [e.apply_symm_apply])
    exact he ▸ categorical_preimage e.symm hC
  have h₀ : Categorical (e ⁻¹' T) := by
    have he : e ⁻¹' T = {x | x.val ∈ embeddedSubcone G J o} :=
      Set.ext (subcone_iff fresh G)
    exact he.symm ▸ hG
  exact hasCategoricalCover_double_subdivision h₀
    (categorical_preimage e (complementary_region hC' f hf lands))
    (fun x => em (e x ∈ T))

end


section CyclicStacked

open RelativeDerivedContiguity (relativeDerived)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh)
open BarycentricGraphDistance (Face Vertex)
open RelativeConeDominatedBase (ConeCoverAt cover_lower_of_nontrivial_undominated_base)
open RelativeConeNestedCarriers (NestedFaceCarriers embedded_subcone_categorical)
open RelativeDerivedConeColours (ImagesContiguous)
open Relation (EqvGen ReflTransGen)

private def generated {V I : Type} (facets : I → Finset V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ facets i}
  isRelLowerSet_faces := by
    rintro s ⟨hne, i, hs⟩
    exact ⟨hne, fun t ht htn => ⟨htn, i, ht.trans hs⟩⟩

private def cyclicFacet {n : ℕ} [NeZero n] (i : Fin n) (d : Fin 3) :
    Finset (Fin (n + 1)) :=
  ({i, i + 1, i + 2, i + 3, i + 4} : Finset (Fin n)).erase (i + Fin.ofNat n (d.val + 1))
    |>.image Fin.castSucc

/-- The original cyclic stacked complex, with a fresh apex available at `Fin.last n`.
Its generating tetrahedra omit one interior vertex of a five-vertex cyclic interval. -/
def cyclicStacked (n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin (n + 1)) :=
  generated (fun t : Fin n × Fin 3 => cyclicFacet t.1 t.2)

private theorem cyclicStacked_fresh (n : ℕ) [NeZero n] :
    Fresh (Fin.last n) (cyclicStacked n) := by
  rintro s ⟨_, ⟨i, d⟩, hs⟩ ha
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hs ha)
  exact (Nat.ne_of_lt v.isLt) (congrArg Fin.val hv)

private abbrev W := Fin 13
private abbrev I := Fin 12
private abbrev T := I × Fin 3
private abbrev E := I × Fin 2

private def shortEdge (t : E) : Finset W :=
  {t.1.castSucc, (t.1 + Fin.ofNat 12 (t.2.val + 1)).castSucc}

private def evenEdge (i : Fin 6) : Finset W :=
  {(⟨2 * i.val, by omega⟩ : I).castSucc, ((⟨2 * i.val, by omega⟩ : I) + 2).castSucc}

private abbrev J12 := cyclicStacked 12
private abbrev G12 := generated shortEdge
private abbrev C12 := generated evenEdge

private def fold (i : I) : I := if i.val % 2 = 0 then i else i - 1

private def liftOld (f : I → I) (i : W) : W :=
  if hi : i.val < 12 then (f ⟨i.val, hi⟩).castSucc else i

private def foldFirst : W → W :=
  liftOld (fun i => if i.val % 4 = 1 then i - 1 else i)

private def foldOld : W → W := liftOld fold

private def anchorCarrier (i : W) : Finset W :=
  if i.val % 4 = 0 then {i} else {liftOld (· - 2) i, i, liftOld (· + 2) i}

private def foldCarrier (i : W) : Finset W := anchorCarrier (foldOld i)

private theorem generated_le {V I L : Type} {f : I → Finset V} {g : L → Finset V}
    (h : ∀ i, ∃ j, f i ⊆ g j) : generated f ≤ generated g := by
  rintro s ⟨hne, i, hs⟩
  obtain ⟨j, hj⟩ := h i
  exact ⟨hne, j, hs.trans hj⟩

private theorem contiguous_generated {V I L : Type} [dec : DecidableEq V]
    {p : I → Finset V} {q : L → Finset V} {f g : V → V}
    (h : ∀ i, ∃ j, (p i).image f ∪ (p i).image g ⊆ q j) :
    ImagesContiguous (generated p) (generated q) f g := by
  intro s hs
  let imageUnion (d : DecidableEq V) : Finset V :=
    letI := d
    s.image f ∪ s.image g
  change imageUnion (Classical.decEq V) ∈ generated q
  rw [congrArg imageUnion (Subsingleton.elim (Classical.decEq V) dec)]
  obtain ⟨hne, i, hsi⟩ := hs
  obtain ⟨j, hj⟩ := h i
  exact ⟨(hne.image f).mono Finset.subset_union_left, j,
    (Finset.union_subset_union
      (Finset.image_subset_image hsi) (Finset.image_subset_image hsi)).trans hj⟩

private def nested_generated {V I L : Type} {p : I → Finset V} {q : L → Finset V}
    (k : V → Finset V)
    (hface : ∀ i, ∀ v ∈ p i, (k v).Nonempty ∧ ∃ j, k v ⊆ q j)
    (hnest : ∀ i, ∀ u ∈ p i, ∀ v ∈ p i, k u ⊆ k v ∨ k v ⊆ k u) :
    NestedFaceCarriers (generated p) (generated q) where
  carrier := k
  face := by
    rintro x ⟨_, i, hi⟩
    exact hface i x (hi (Finset.mem_singleton_self x))
  nested := by
    rintro s ⟨_, i, hi⟩ x hx y hy
    exact hnest i x (hi hx) y (hi hy)

-- The finite checks are on the facet or edge generators.
set_option maxRecDepth 8192 in
private theorem g12_le : G12 ≤ J12 := by
  apply generated_le
  exact (by decide : ∀ i : E, ∃ j : T, shortEdge i ⊆ cyclicFacet j.1 j.2)

set_option maxRecDepth 8192 in
private theorem c12_le : C12 ≤ J12 := by
  apply generated_le
  exact (by decide : ∀ i : Fin 6, ∃ j : T, evenEdge i ⊆ cyclicFacet j.1 j.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private theorem g12_chain : ReflTransGen (ImagesContiguous G12 J12) id foldOld := by
  refine (ReflTransGen.single (b := foldFirst) ?_).tail ?_
  · apply contiguous_generated
    exact (by decide : ∀ i : E, ∃ j : T,
      (shortEdge i).image id ∪ (shortEdge i).image foldFirst ⊆ cyclicFacet j.1 j.2)
  · apply contiguous_generated
    exact (by decide : ∀ i : E, ∃ j : T,
      (shortEdge i).image foldFirst ∪ (shortEdge i).image foldOld ⊆ cyclicFacet j.1 j.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private def g12_carriers : NestedFaceCarriers G12 J12 := by
  apply nested_generated foldCarrier
  · exact (by decide : ∀ i : E, ∀ v ∈ shortEdge i, (foldCarrier v).Nonempty ∧
      ∃ j : T, foldCarrier v ⊆ cyclicFacet j.1 j.2)
  · exact (by decide : ∀ i : E, ∀ u ∈ shortEdge i, ∀ v ∈ shortEdge i,
      foldCarrier u ⊆ foldCarrier v ∨ foldCarrier v ⊆ foldCarrier u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private def c12_carriers : NestedFaceCarriers C12 J12 := by
  apply nested_generated anchorCarrier
  · exact (by decide : ∀ i : Fin 6, ∀ v ∈ evenEdge i, (anchorCarrier v).Nonempty ∧
      ∃ j : T, anchorCarrier v ⊆ cyclicFacet j.1 j.2)
  · exact (by decide : ∀ i : Fin 6, ∀ u ∈ evenEdge i, ∀ v ∈ evenEdge i,
      anchorCarrier u ⊆ anchorCarrier v ∨ anchorCarrier v ⊆ anchorCarrier u)

private theorem anchor_mem (v : W) : v ∈ anchorCarrier v := by
  unfold anchorCarrier
  split <;> simp

private def support (t : T) : Finset W :=
  if t.2 = 0 then {t.1.castSucc, (t.1 + 3).castSucc}
  else if t.2 = 1 then {t.1.castSucc, (t.1 + 4).castSucc}
  else {t.1.castSucc, (t.1 + 1).castSucc, (t.1 + 2).castSucc}

private def rightEnd (t : T) : I :=
  t.1 + (if t.2 = 0 then 3 else if t.2 = 1 then 4 else 2)

private def firstVertex (t : T) : W :=
  (if t.2 = 2 ∧ (rightEnd t).val % 4 = 1 then rightEnd t - 1 else rightEnd t).castSucc

private def lastVertex (t : T) : W :=
  (if (rightEnd t).val % 2 = 0 then rightEnd t
   else if t.2 = 2 ∨ (rightEnd t).val % 4 = 3 then rightEnd t + 1
   else rightEnd t - 1).castSucc

private def oldRow (pick : T → W) (s : Finset W) : Finset W :=
  (Finset.univ.filter (fun t : T => support t ⊆ s)).image pick

private theorem oldRow_mono (pick : T → W) : Monotone (oldRow pick) := by
  intro s t h
  apply Finset.image_subset_image
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans h⟩

private def baseWindow : Finset W := {0, 1, 2, 3, 4}

private def rotateOld (i : I) : W → W := liftOld (i + ·)

private theorem rotateOld_apply (i a : I) :
    rotateOld i a.castSucc = (i + a).castSucc := by
  unfold rotateOld liftOld
  have h := a.isLt
  simp [h]

private theorem rotate_shortEdge (i : I) (e : E) :
    (shortEdge e).image (rotateOld i) = shortEdge (i + e.1, e.2) := by
  simp [shortEdge, rotateOld_apply, add_assoc]

private theorem rotate_support (i : I) (t : T) :
    (support t).image (rotateOld i) = support (i + t.1, t.2) := by
  unfold support
  split
  · simp [*, rotateOld_apply, add_assoc]
  · split <;> simp [*, rotateOld_apply, add_assoc]

private theorem facet_in_window (i : I) (d : Fin 3) :
    cyclicFacet i d ⊆ baseWindow.image (rotateOld i) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  have hx' := Finset.mem_of_mem_erase hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  have reach (a : I) (h : a.castSucc ∈ baseWindow) :
      (i + a).castSucc ∈ baseWindow.image (rotateOld i) := by
    rw [← rotateOld_apply]
    exact Finset.mem_image_of_mem _ h
  rcases hx' with rfl | rfl | rfl | rfl | rfl
  · simpa using reach 0 (by decide)
  · exact reach 1 (by decide)
  · exact reach 2 (by decide)
  · exact reach 3 (by decide)
  · exact reach 4 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Each branch checks one subset of the five-vertex window.
private theorem support_in_window :
    ∀ s ∈ baseWindow.powerset, s.Nonempty →
      (∃ e : Fin 5 × Fin 2, s ⊆ shortEdge (Fin.ofNat 12 e.1.val, e.2)) ∨
      ∃ j : Fin 5 × Fin 3, support (Fin.ofNat 12 j.1.val, j.2) ⊆ s := by
  intro s hs hne
  have h : s = baseWindow.filter (fun v => v ∈ s) := by
    ext v
    exact ⟨fun hv => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hs hv, hv⟩,
      fun hv => (Finset.mem_filter.mp hv).2⟩
  by_cases h₀ : (0 : W) ∈ s <;> by_cases h₁ : (1 : W) ∈ s <;>
    by_cases h₂ : (2 : W) ∈ s <;> by_cases h₃ : (3 : W) ∈ s <;>
      by_cases h₄ : (4 : W) ∈ s
  all_goals
    simp [baseWindow, Finset.filter_insert, Finset.filter_singleton, h₀, h₁, h₂, h₃, h₄] at h
    subst s
    decide

private theorem support_exists (t : T) (s : Finset W)
    (hs : s ∈ (cyclicFacet t.1 t.2).powerset) (hne : s.Nonempty) :
      (∃ e : E, s ⊆ shortEdge e) ∨ ∃ j : T, support j ⊆ s := by
  let r := rotateOld t.1
  let u := baseWindow.filter (fun v => r v ∈ s)
  have image : u.image r = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
        (facet_in_window t.1 t.2 (Finset.mem_powerset.mp hs hx))
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hx⟩)
  have ine : u.Nonempty := by
    rw [← image] at hne
    exact Finset.Nonempty.of_image hne
  rcases support_in_window u (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) ine with
    ⟨⟨a, k⟩, h⟩ | ⟨⟨a, k⟩, h⟩
  · left
    refine ⟨(t.1 + Fin.ofNat 12 a.val, k), ?_⟩
    rw [← rotate_shortEdge t.1 (Fin.ofNat 12 a.val, k), ← image]
    exact Finset.image_subset_image h
  · right
    refine ⟨(t.1 + Fin.ofNat 12 a.val, k), ?_⟩
    rw [← rotate_support t.1 (Fin.ofNat 12 a.val, k), ← image]
    exact Finset.image_subset_image h

set_option maxRecDepth 8192 in
private theorem first_in_support : ∀ t : T, firstVertex t ∈ support t := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private theorem row_union_in_facet : ∀ t : T, ∃ j : T,
    oldRow firstVertex (cyclicFacet t.1 t.2) ∪ oldRow lastVertex (cyclicFacet t.1 t.2)
      ⊆ cyclicFacet j.1 j.2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private theorem last_in_edge : ∀ t : T, ∃ j : Fin 6,
    oldRow lastVertex (cyclicFacet t.1 t.2) ⊆ evenEdge j := by decide

private theorem some_support (s : OldComplement G12 J12) :
    ∃ j : T, support j ⊆ s.val.val := by
  obtain ⟨h, ⟨i, d⟩, hs⟩ := s.val.property
  rcases support_exists (i, d) _ (Finset.mem_powerset.mpr hs) h with hG | hU
  · exact (s.property ⟨h, hG⟩).elim
  · exact hU

private theorem row_nonempty (pick : T → W) (s : OldComplement G12 J12) :
    (oldRow pick s.val.val).Nonempty := by
  obtain ⟨t, ht⟩ := some_support s
  exact ⟨pick t, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

private theorem row_union_face (s : OldComplement G12 J12) :
    oldRow firstVertex s.val.val ∪ oldRow lastVertex s.val.val ∈ J12 := by
  obtain ⟨_, ⟨i, d⟩, hs⟩ := s.val.property
  obtain ⟨j, hj⟩ := row_union_in_facet (i, d)
  exact ⟨(row_nonempty _ s).mono Finset.subset_union_left, j,
    (Finset.union_subset_union (oldRow_mono _ hs) (oldRow_mono _ hs)).trans hj⟩

private theorem last_row_face (s : OldComplement G12 J12) :
    oldRow lastVertex s.val.val ∈ C12 := by
  obtain ⟨_, ⟨i, d⟩, hs⟩ := s.val.property
  obtain ⟨j, hj⟩ := last_in_edge (i, d)
  exact ⟨row_nonempty _ s, j, (oldRow_mono _ hs).trans hj⟩

private def firstRow : OldComplement G12 J12 →o Face J12 :=
  ⟨fun s => ⟨oldRow firstVertex s.val.val, by
      apply (J12.isRelLowerSet_faces (row_union_face s)).2 Finset.subset_union_left
      exact row_nonempty _ s⟩,
    fun _ _ h => oldRow_mono _ h⟩

private def middleRow : OldComplement G12 J12 →o Face J12 :=
  ⟨fun s => ⟨_, row_union_face s⟩,
    fun _ _ h => Finset.union_subset_union (oldRow_mono _ h) (oldRow_mono _ h)⟩

private def lastRow : OldComplement G12 J12 →o Face J12 :=
  ⟨fun s => ⟨_, c12_le (last_row_face s)⟩, fun _ _ h => oldRow_mono _ h⟩

/-- The twelve-vertex cyclic stacked base has a lower two-cover at ordinary
depth two of its original relative derived cone. -/
theorem cyclicStacked12_two_cover : ConeCoverAt (Fin.last 12) (cyclicStacked 12) 2 2 := by
  have fresh := cyclicStacked_fresh 12
  have catG := embedded_subcone_categorical fresh g12_le foldOld g12_chain
    g12_carriers (fun x _ => anchor_mem (foldOld x))
  have catC := embedded_subcone_categorical fresh c12_le id .refl
    c12_carriers (fun x _ => anchor_mem x)
  refine two_cover_of_subcomplex_complement fresh catG catC lastRow ?_ last_row_face
  have hcut : firstRow ≤ complementInclusion G12 J12 := by
    intro s v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp ht).2 (first_in_support t)
  have hfirst : firstRow ≤ middleRow := fun _ => Finset.subset_union_left
  have hlast : lastRow ≤ middleRow := fun _ => Finset.subset_union_right
  exact .trans _ _ _ (.symm _ _ (.rel _ _ hcut))
    (.trans _ _ _ (.rel _ _ hfirst) (.symm _ _ (.rel _ _ hlast)))


private theorem facet_card : ∀ t : T, (cyclicFacet t.1 t.2).card = 4 := by decide

private theorem facet_mem (t : T) : cyclicFacet t.1 t.2 ∈ J12 :=
  ⟨Finset.card_pos.mp (by rw [facet_card t]; decide), t, Finset.Subset.rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Reduce the finite generator checks in the kernel.
private theorem facet_avoiding : ∀ a : I, ∀ w : W, w ≠ a.castSucc →
    ∃ t : T, a.castSucc ∈ cyclicFacet t.1 t.2 ∧ w ∉ cyclicFacet t.1 t.2 := by decide

private theorem root12 : ({(0 : I).castSucc} : Finset W) ∈ J12 := by
  have hmem : (0 : I).castSucc ∈ cyclicFacet (0 : I) (0 : Fin 3) := by decide
  exact ⟨Finset.singleton_nonempty _, (0, 0), Finset.singleton_subset_iff.mpr hmem⟩

/-- The original twelve-vertex cyclic stacked relative cone has stable
category exactly two. Its two-cover occurs at depth two. -/
theorem cyclicStacked12_stable_category_two :
    IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last 12) (cyclicStacked 12) depth k} 2 := by
  let _ : DecidableEq W := Classical.decEq _
  have fresh := cyclicStacked_fresh 12
  have old (a : Vertex J12) : a.val.val < 12 := by
    have ha : a.val ≠ Fin.last 12 := fun h =>
      fresh _ a.property (h ▸ Finset.mem_singleton_self a.val)
    have hlt := a.val.isLt
    rw [ne_eq, Fin.ext_iff, Fin.val_last] at ha
    omega
  have undominated (a : Vertex J12) (w : W)
      (h : ∀ F ∈ J12, a.val ∈ F → insert w F ∈ J12) : w = a.val := by
    by_contra hne
    let i : I := ⟨a.val.val, old a⟩
    have hae : i.castSucc = a.val := Fin.ext rfl
    obtain ⟨t, ha, hw⟩ := facet_avoiding i w (hae ▸ hne)
    rw [hae] at ha
    obtain ⟨_, ⟨j, d⟩, hj⟩ := h _ (facet_mem t) ha
    have hc := Finset.card_le_card hj
    rw [Finset.card_insert_of_notMem hw, facet_card t, facet_card (j, d)] at hc
    omega
  have nonisolated (a : Vertex J12) :
      ∃ F : Face J12, a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val := by
    obtain ⟨_, t, ht⟩ := a.property
    refine ⟨⟨_, facet_mem t⟩, ht (Finset.mem_singleton_self _), ?_⟩
    by_contra! hn
    have hs : cyclicFacet t.1 t.2 ⊆ {a.val} :=
      fun w hw => Finset.mem_singleton.mpr (hn w hw)
    have hc := Finset.card_le_card hs
    rw [facet_card t, Finset.card_singleton] at hc
    omega
  refine ⟨⟨2, cyclicStacked12_two_cover⟩, ?_⟩
  rintro k ⟨d, hd⟩
  exact cover_lower_of_nontrivial_undominated_base fresh undominated nonisolated
    ⟨_, root12⟩ d k hd

end CyclicStacked

#print axioms embedded_subcone_apex_chain
#print axioms embedded_subcone_categorical
#print axioms two_cover_of_subcomplex_complement
#print axioms cyclicStacked12_two_cover
#print axioms cyclicStacked12_stable_category_two

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSubcomplexGluing
