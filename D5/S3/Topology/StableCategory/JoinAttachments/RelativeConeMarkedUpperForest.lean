/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeMarkedUpperForest
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeMarkedUpperForest
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An upper forest after marking supports gives a stable relative cone two-cover. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import D5.S3.Topology.StableCategory.FacetIntersections.ForestCompression

/-!
A two-cover for the first relative derived cone retaining its original base.
The first region moves exterior labels into old blocks and factors through
a height-two image. The second retains the upper forest and folds to the apex.

The construction follows “A two-cover for retained three-dimensional bases
with a marked upper-incidence forest” (q63-forest-after-marked-supports.txt).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeMarkedUpperForest

open Relation (EqvGen)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh cone augmented_downward)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open RelativeDerivedContiguity (relativeDerived)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open MarkedNerveGraphAbsorption (hasCategoricalCover_of_height_two_factors)
open RelativeConeFacePartition
  (ConeFace AugFace old flag LabelRow identityRow diagonal diagonal_identity
    diagonal_fence diagonal_to_apex apexFace coneFaceIso)
open FacetIntersections.ForestCompression (comparabilityGraph)
open private exists_nonisolated_leaf comparabilityGraph_adj from
  D5.S3.Topology.StableCategory.FacetIntersections.ForestCompression
open private augFace_ne_bot_iff augRank augRank_strict transportContractibility from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem forest_fence_aux (n : ℕ) :
    ∀ {X : Type} [PartialOrder X] [Fintype X], Fintype.card X = n →
    (comparabilityGraph X).IsAcyclic →
    ∃ f : X →o X, EqvGen (· ≤ ·) OrderHom.id f ∧
      ∀ a b, f a ≤ f b → f a = f b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ hn forest
    by_cases edges : ∃ a b, (comparabilityGraph X).Adj a b
    · obtain ⟨a, b, hab, leaf⟩ := exists_nonisolated_leaf forest edges
      let Y := {x : X // x ≠ a}
      let b' : Y := ⟨b, hab.ne.symm⟩
      let incl : Y →o X := ⟨Subtype.val, fun _ _ h => h⟩
      have unique {x : X} (hx : a < x ∨ x < a) : x = b :=
        leaf ((comparabilityGraph_adj a x).2 hx) hab
      let r : X →o Y := {
        toFun x := if hx : x = a then b' else ⟨x, hx⟩
        monotone' := by
          intro x y hxy
          rcases eq_or_lt_of_le hxy with rfl | hlt
          · exact le_rfl
          · change (if hx : x = a then b' else ⟨x, hx⟩).val ≤
              (if hy : y = a then b' else ⟨y, hy⟩).val
            by_cases hx : x = a
            · subst x
              rw [dite_eq_left rfl, dite_eq_right hlt.ne.symm]
              exact (unique (Or.inl hlt)).symm.le
            · by_cases hy : y = a
              · subst y
                rw [dite_eq_right hx, dite_eq_left rfl]
                exact (unique (Or.inr hlt)).le
              · simpa only [dite_eq_right hx, dite_eq_right hy] using hxy }
      have step : EqvGen (· ≤ ·) (OrderHom.id : X →o X) (incl.comp r) := by
        rcases (comparabilityGraph_adj a b).1 hab with hup | hdown
        · apply EqvGen.rel
          intro x
          change x ≤ (if hx : x = a then b' else ⟨x, hx⟩).val
          split
          · next hx => exact hx ▸ hup.le
          · exact le_rfl
        · apply EqvGen.symm
          apply EqvGen.rel
          intro x
          change (if hx : x = a then b' else ⟨x, hx⟩).val ≤ x
          split
          · next hx => exact hx ▸ hdown.le
          · exact le_rfl
      let : Fintype Y := Fintype.ofFinite Y
      have smaller : Fintype.card Y < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := a) (by simp)
      have forestY : (comparabilityGraph Y).IsAcyclic := by
        apply forest.comap ⟨Subtype.val, ?_⟩ Subtype.val_injective
        intro x y hxy
        exact (comparabilityGraph_adj x.val y.val).2 ((comparabilityGraph_adj x y).1 hxy)
      obtain ⟨f, hf, hs⟩ := ih (Fintype.card Y) smaller rfl forestY
      refine ⟨incl.comp (f.comp r), .trans _ _ _ step ?_, fun x y hxy => ?_⟩
      · exact map_fence (fun g : Y →o Y => incl.comp (g.comp r))
          (fun _ _ h => .rel _ _ (fun x => incl.monotone (OrderHom.le_def.mp h (r x)))) hf
      · exact congrArg incl (hs (r x) (r y) hxy)
    · refine ⟨OrderHom.id, .refl _, fun a b hab => ?_⟩
      by_contra hne
      exact edges ⟨a, b, (comparabilityGraph_adj a b).2
        (Or.inl (lt_of_le_of_ne hab hne))⟩

variable {V : Type} {J : PreAbstractSimplicialComplex V}

local instance baseBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

private abbrev P (J : PreAbstractSimplicialComplex V) := ConeFace (AugFace J)

/-- The vertices remaining after deleting marked triangles and tetrahedra. -/
abbrev UnmarkedUpper (J : PreAbstractSimplicialComplex V) (M : Set (AugFace J)) :=
  {a : AugFace J // 3 ≤ a.val.card ∧ a ∉ M}

/-- Triangle–tetrahedron containment edges between the remaining old faces. -/
abbrev upperIncidence (J : PreAbstractSimplicialComplex V) (M : Set (AugFace J)) :
    SimpleGraph (UnmarkedUpper J M) :=
  SimpleGraph.fromRel fun a b => a.val.val.card = 3 ∧ b.val.val.card = 4 ∧ a ≤ b

private theorem upperIncidence_eq {M : Set (AugFace J)}
    (bound : ∀ a : AugFace J, a.val.card ≤ 4) :
    upperIncidence J M = comparabilityGraph (UnmarkedUpper J M) := by
  ext a b
  have ranks {x y : UnmarkedUpper J M} (h : x < y) :
      x.val.val.card = 3 ∧ y.val.val.card = 4 ∧ x ≤ y := by
    have hx := x.property.1
    have hy := bound y.val
    have hlt : x.val.val.card < y.val.val.card := Finset.card_lt_card h
    exact ⟨by omega, by omega, h.le⟩
  have strict {x y : UnmarkedUpper J M} (h : x.val.val.card = 3 ∧ y.val.val.card = 4 ∧ x ≤ y) :
      x < y := lt_of_le_of_ne h.2.2 (fun e => by have h' := h.2.1; rw [← e, h.1] at h'; omega)
  exact ⟨fun h => (comparabilityGraph_adj a b).2 (h.2.imp strict strict),
    fun h => ⟨h.1, ((comparabilityGraph_adj a b).1 h).imp ranks ranks⟩⟩

private theorem bot_iff (a : AugFace J) : a = ⊥ ↔ a.val = ∅ :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem chain_compare {x : P J} {a b : AugFace J}
    (ha : a ∈ flag x) (hb : b ∈ flag x) : a ≤ b ∨ b ≤ a := by
  by_cases he : a = b
  · exact Or.inl he.le
  · exact x.property.2.1 ha hb he

private theorem le_label_of_card_le {x : P J} {a b : AugFace J}
    (ha : a ∈ flag x) (hb : b ∈ flag x) (h : a.val.card ≤ b.val.card) : a ≤ b := by
  rcases chain_compare ha hb with hab | hba
  · exact hab
  · exact (Subtype.ext (Finset.eq_of_subset_of_card_le hba h).symm : a = b).le

private theorem card_pos_of_mem_flag {x : P J} (hx : ⊥ ∉ flag x)
    {a : AugFace J} (ha : a ∈ flag x) : 0 < a.val.card :=
  Finset.card_pos.mpr ((augFace_ne_bot_iff a).mp (fun e => hx (e ▸ ha)))

/-- Only the size of the selected pair matters for meeting a mark. -/
private def pair (a : AugFace J) : Finset V :=
  Classical.choose (Finset.exists_subset_card_eq (min_le_right 2 a.val.card))

private theorem pair_spec (a : AugFace J) : pair a ⊆ a.val ∧ (pair a).card = min 2 a.val.card :=
  Classical.choose_spec (Finset.exists_subset_card_eq (min_le_right 2 a.val.card))

private def firstColour (M : Set (AugFace J)) (x : P J) : Prop :=
  ⊥ ∉ flag x ∧
    ((∃ e : Finset V, e.card ≤ 2 ∧ (old x).val ⊆ e ∧ ∀ a ∈ flag x, pair a ⊆ e) ∨
      old x ∈ M ∨ ∃ a ∈ flag x, a ∈ M)

private theorem firstColour_of_low {M : Set (AugFace J)} {x : P J} (hx : ⊥ ∉ flag x)
    (ho : (old x).val.card ≤ 2) (hf : ∀ a ∈ flag x, a.val.card ≤ 2) :
    firstColour M x := by
  refine ⟨hx, Or.inl ?_⟩
  by_cases h : (flag x).Nonempty
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (flag x) (fun a => a.val.card) h
    exact ⟨a.val, hf a ha, x.property.2.2 a ha,
      fun b hb => (pair_spec b).1.trans (le_label_of_card_le hb ha (hmax b hb))⟩
  · exact ⟨(old x).val, ho, le_rfl, fun a ha => (h ⟨a, ha⟩).elim⟩

private abbrev keep (M : Set (AugFace J)) (a : AugFace J) : Prop :=
  a = ⊥ ∨ (3 ≤ a.val.card ∧ a ∉ M)

private abbrev CapLabels (M : Set (AugFace J)) := {a : AugFace J // keep M a}

local instance capBot (M : Set (AugFace J)) : OrderBot (CapLabels M) :=
  Subtype.orderBot (show keep M (⊥ : AugFace J) from Or.inl rfl)

private theorem old_unmarked {M : Set (AugFace J)} (high : ∀ a ∈ M, 3 ≤ a.val.card)
    {x : P J} (hx : ¬ firstColour M x) : old x ∉ M := by
  intro hm
  apply hx
  refine ⟨fun hb => ?_, Or.inr (Or.inl hm)⟩
  have ho : old x = ⊥ := le_bot_iff.mp (x.property.2.2 _ hb)
  have hc := high _ hm
  rw [(bot_iff _).mp ho, Finset.card_empty] at hc
  omega

private def cutOld (M : Set (AugFace J)) (a : AugFace J) : CapLabels M :=
  if h : 3 ≤ a.val.card ∧ a ∉ M then ⟨a, Or.inr h⟩ else ⊥

private def cut (M : Set (AugFace J)) (high : ∀ a ∈ M, 3 ≤ a.val.card) :
    {x : P J // ¬ firstColour M x} →o ConeFace (CapLabels M) where
  toFun x := by
    refine ⟨(cutOld M (old x.val), (flag x.val).subtype (keep M)), ?_, ?_, ?_⟩
    · by_cases ho : 3 ≤ (old x.val).val.card
      · left
        rw [cutOld, dite_eq_left ⟨ho, old_unmarked high x.property⟩]
        intro h
        have hzero := (bot_iff _).mp (congrArg Subtype.val h)
        rw [hzero, Finset.card_empty] at ho
        omega
      · right
        by_cases hb : ⊥ ∈ flag x.val
        · exact ⟨⊥, Finset.mem_subtype.mpr hb⟩
        · have hm : ∀ a ∈ flag x.val, a ∉ M := fun a ha hm =>
            x.property ⟨hb, Or.inr (Or.inr ⟨a, ha, hm⟩)⟩
          have he : ∃ a ∈ flag x.val, 3 ≤ a.val.card := by
            by_contra! h
            exact x.property (firstColour_of_low hb (by omega) (fun a ha => by
              have := h a ha
              omega))
          obtain ⟨a, ha, hr⟩ := he
          exact ⟨⟨a, Or.inr ⟨hr, hm a ha⟩⟩, Finset.mem_subtype.mpr ha⟩
    · intro a ha b hb hne
      exact x.val.property.2.1 (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
        (fun h => hne (Subtype.ext h))
    · intro a ha
      by_cases ho : 3 ≤ (old x.val).val.card ∧ old x.val ∉ M
      · rw [cutOld, dite_eq_left ho]
        exact x.val.property.2.2 _ (Finset.mem_subtype.mp ha)
      · rw [cutOld, dite_eq_right ho]
        exact bot_le
  monotone' := by
    intro x y hxy
    refine ⟨?_, Finset.subtype_mono hxy.2⟩
    change cutOld M (old x.val) ≤ cutOld M (old y.val)
    by_cases hx : 3 ≤ (old x.val).val.card ∧ old x.val ∉ M
    · have hy : 3 ≤ (old y.val).val.card ∧ old y.val ∉ M :=
        ⟨hx.1.trans (Finset.card_le_card hxy.1), old_unmarked high y.property⟩
      rw [cutOld, dite_eq_left hx, cutOld, dite_eq_left hy]
      change old x.val ≤ old y.val
      exact hxy.1
    · rw [cutOld, dite_eq_right hx]
      exact bot_le

private def embedCap (M : Set (AugFace J)) : ConeFace (CapLabels M) →o P J where
  toFun x := by
    refine ⟨((old x).val, (flag x).image Subtype.val), ?_, ?_, ?_⟩
    · exact x.property.1.imp (fun h he => h (Subtype.ext he)) (fun h => h.image _)
    · rw [Finset.coe_image]
      let val : CapLabels M →o AugFace J := ⟨Subtype.val, fun _ _ h => h⟩
      exact x.property.2.1.image val
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact x.property.2.2 b hb
  monotone' := fun _ _ h => ⟨h.1, Finset.image_subset_image h.2⟩

private theorem cut_descends (M : Set (AugFace J)) (high : ∀ a ∈ M, 3 ≤ a.val.card)
    (x : {x : P J // ¬ firstColour M x}) : embedCap M (cut M high x) ≤ x.val := by
  refine ⟨?_, ?_⟩
  · change (cutOld M (old x.val)).val ≤ old x.val
    unfold cutOld
    split
    · exact le_rfl
    · exact bot_le
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_subtype.mp hb

private theorem cap_high {M : Set (AugFace J)} (a : CapLabels M) (ha : a ≠ ⊥) :
    3 ≤ a.val.val.card ∧ a.val ∉ M :=
  a.property.resolve_left (fun h => ha (Subtype.ext h))

private def liftUpper {M : Set (AugFace J)} (f : UnmarkedUpper J M →o UnmarkedUpper J M) :
    CapLabels M →o CapLabels M where
  toFun a := if h : a = ⊥ then ⊥ else
    ⟨(f ⟨a.val, cap_high a h⟩).val, Or.inr (f ⟨a.val, cap_high a h⟩).property⟩
  monotone' := by
    intro a b hab
    dsimp only
    by_cases ha : a = ⊥
    · rw [dite_eq_left ha]
      exact bot_le
    · have hb : b ≠ ⊥ := fun h => ha (le_bot_iff.mp (h ▸ hab))
      rw [dite_eq_right ha, dite_eq_right hb]
      exact f.monotone (show (⟨a.val, cap_high a ha⟩ : UnmarkedUpper J M) ≤
        ⟨b.val, cap_high b hb⟩ from hab)

private theorem cap_categorical [Finite V] (M : Set (AugFace J))
    (bound : ∀ a : AugFace J, a.val.card ≤ 4)
    (forest : (comparabilityGraph (UnmarkedUpper J M)).IsAcyclic) :
    Categorical (Set.univ : Set (ConeFace (CapLabels M))) := by
  let : Fintype (UnmarkedUpper J M) := Fintype.ofFinite _
  obtain ⟨f, hf, hs⟩ := forest_fence_aux _ rfl forest
  let U := (Set.univ : Set (ConeFace (CapLabels M)))
  let lift (g : UnmarkedUpper J M →o UnmarkedUpper J M) : LabelRow U :=
    ⟨liftUpper g, by
      intro x hx
      change liftUpper g (old x.val) ≠ ⊥
      rw [show liftUpper g (old x.val) = ⟨(g ⟨(old x.val).val,
          cap_high _ hx⟩).val, Or.inr (g ⟨(old x.val).val, cap_high _ hx⟩).property⟩ by
        simp only [liftUpper, OrderHom.coe_mk, dite_eq_right hx]]
      intro h
      have hr := (g ⟨(old x.val).val, cap_high _ hx⟩).property.1
      have hv := (bot_iff _).mp (congrArg Subtype.val h)
      rw [hv, Finset.card_empty] at hr
      omega⟩
  have hom : liftUpper (OrderHom.id : UnmarkedUpper J M →o UnmarkedUpper J M) =
      OrderHom.id := by
    apply OrderHom.ext
    funext a
    change (if h : a = ⊥ then ⊥ else _) = a
    split
    · next h => exact h.symm
    · exact Subtype.ext rfl
  have init : lift (OrderHom.id : UnmarkedUpper J M →o UnmarkedUpper J M) = identityRow U := by
    change LabelRow.mk (liftUpper _) _ = LabelRow.mk OrderHom.id _
    congr 1
  have liftPath {g k : UnmarkedUpper J M →o UnmarkedUpper J M}
      (h : EqvGen (· ≤ ·) g k) :
      EqvGen (fun a b : LabelRow U => a.hom ≤ b.hom) (lift g) (lift k) := by
    induction h with
    | rel g k hgk =>
      apply EqvGen.rel
      intro a
      change liftUpper g a ≤ liftUpper k a
      by_cases ha : a = ⊥
      · simp only [liftUpper, OrderHom.coe_mk, dite_eq_left ha, le_refl]
      · simp only [liftUpper, OrderHom.coe_mk, dite_eq_right ha]
        exact hgk ⟨a.val, cap_high a ha⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  have path : EqvGen (fun a b : LabelRow U => a.hom ≤ b.hom) (identityRow U) (lift f) :=
    init ▸ liftPath hf
  have small (a b : CapLabels M) (ha : (lift f).hom a ≠ ⊥)
      (hab : (lift f).hom a ≤ (lift f).hom b) : (lift f).hom a = (lift f).hom b := by
    have hna : a ≠ ⊥ := by
      rintro rfl
      exact ha (by simp [lift, liftUpper])
    have hnb : b ≠ ⊥ := by
      rintro rfl
      exact ha (le_bot_iff.mp (by simpa [lift, liftUpper] using hab))
    change liftUpper f a ≤ liftUpper f b at hab
    change liftUpper f a = liftUpper f b
    simp only [liftUpper, OrderHom.coe_mk, dite_eq_right hna, dite_eq_right hnb] at hab ⊢
    exact Subtype.ext (congrArg (fun x : UnmarkedUpper J M => x.val) (hs ⟨a.val, cap_high a hna⟩
      ⟨b.val, cap_high b hnb⟩ hab))
  refine ⟨apexFace, ?_⟩
  rw [← diagonal_identity U]
  exact .trans _ _ _ (diagonal_fence (fun a : CapLabels M => augRank J a.val)
    (fun _ _ h => augRank_strict J h) 4 (fun a => bound a.val) path)
    (diagonal_to_apex (lift f) small)

private theorem secondColour_categorical [Finite V] (M : Set (AugFace J))
    (high : ∀ a ∈ M, 3 ≤ a.val.card) (bound : ∀ a : AugFace J, a.val.card ≤ 4)
    (forest : (comparabilityGraph (UnmarkedUpper J M)).IsAcyclic) :
    Categorical {x : P J | ¬ firstColour M x} := by
  obtain ⟨a, ha⟩ := cap_categorical M bound forest
  let r : {x : P J // ¬ firstColour M x} →o {x : ConeFace (CapLabels M) // x ∈ Set.univ} :=
    ⟨fun x => ⟨cut M high x, trivial⟩, (cut M high).monotone⟩
  refine ⟨embedCap M a, .trans _ ((embedCap M).comp (cut M high)) _
    (.symm _ _ (.rel _ _ (fun x => cut_descends M high x))) ?_⟩
  exact map_fence (fun f => (embedCap M).comp (f.comp r))
    (fun _ _ h => .rel _ _ (fun x => (embedCap M).monotone (OrderHom.le_def.mp h (r x)))) ha

private def Separate (B : Set (Face J)) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b.val ∩ c.val).card ≤ 1

private theorem blocks_eq {B : Set (Face J)} (sep : Separate B)
    {b c : Face J} (hb : b ∈ B) (hc : c ∈ B) {s : Finset V}
    (hr : 2 ≤ s.card) (hsb : s ⊆ b.val) (hsc : s ⊆ c.val) : b = c := by
  by_contra h
  exact (Nat.not_succ_le_self 1) (hr.trans ((Finset.card_le_card
    (Finset.subset_inter hsb hsc)).trans (sep b hb c hc h)))

private theorem mark_blocks_eq {B : Set (Face J)} (sep : Separate B)
    {a t u : AugFace J} (bound : a.val.card ≤ 4)
    (ht : 3 ≤ t.val.card) (hu : 3 ≤ u.val.card) (hta : t ≤ a) (hua : u ≤ a)
    {b c : Face J} (hb : b ∈ B) (hc : c ∈ B)
    (htb : t.val ⊆ b.val) (huc : u.val ⊆ c.val) : b = c := by
  apply blocks_eq sep hb hc (s := t.val ∩ u.val)
  · have h := Finset.card_union_add_card_inter t.val u.val
    have hle := (Finset.card_le_card (Finset.union_subset hta hua)).trans bound
    omega
  · exact Finset.inter_subset_left.trans htb
  · exact Finset.inter_subset_right.trans huc

private theorem exists_anchors [Nonempty V] (M : Set (AugFace J)) (B : Set (Face J))
    (high : ∀ a ∈ M, 3 ≤ a.val.card) (bound : ∀ a : AugFace J, a.val.card ≤ 4)
    (cover : ∀ a ∈ M, ∃ b ∈ B, a.val ⊆ b.val) (sep : Separate B) :
    ∃ m : AugFace J → V, ∀ a : AugFace J, a ≠ ⊥ →
      m a ∈ pair a ∧ ∀ t ∈ M, t ≤ a → ∀ b ∈ B, t.val ⊆ b.val → m a ∈ b.val := by
  have chooseAnchor (a : AugFace J) : ∃ v : V, a ≠ ⊥ →
      v ∈ pair a ∧ ∀ t ∈ M, t ≤ a → ∀ b ∈ B, t.val ⊆ b.val → v ∈ b.val := by
    by_cases ha : a = ⊥
    · exact ⟨Classical.choice ‹Nonempty V›, fun h => (h ha).elim⟩
    by_cases h : ∃ t ∈ M, t ≤ a
    · obtain ⟨t, ht, hta⟩ := h
      obtain ⟨b, hb, htb⟩ := cover t ht
      have hr := high t ht
      have hta' := Finset.card_le_card hta
      have hp : (pair a).card = 2 := (pair_spec a).2.trans (min_eq_left (by omega))
      obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card (pair_spec a).1 hta
        (by have := bound a; omega)
      obtain ⟨hvp, hvt⟩ := Finset.mem_inter.mp hv
      refine ⟨v, fun _ => ⟨hvp, fun u hu hua c hc huc => ?_⟩⟩
      have he : b = c := mark_blocks_eq sep (bound a) hr (high u hu) hta hua hb hc htb huc
      exact he ▸ htb hvt
    · have hp : 0 < (pair a).card := by
        rw [(pair_spec a).2]
        exact lt_min (by decide) (Finset.card_pos.mpr ((augFace_ne_bot_iff a).mp ha))
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
      exact ⟨v, fun _ => ⟨hv, fun t ht hta => (h ⟨t, ht, hta⟩).elim⟩⟩
  exact ⟨fun a => Classical.choose (chooseAnchor a),
    fun a => Classical.choose_spec (chooseAnchor a)⟩

private def oldAt (m : AugFace J → V) (k : ℕ) (x : P J) : Finset V :=
  (old x).val ∪ ((flag x).filter (fun a => a.val.card ≤ k)).image m

private theorem mem_oldAt {m : AugFace J → V} {k : ℕ} {x : P J} {v : V}
    (h : v ∈ oldAt m k x) :
    v ∈ (old x).val ∨ ∃ a ∈ flag x, a.val.card ≤ k ∧ m a = v := by
  rcases Finset.mem_union.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, rfl⟩

private theorem oldAt_subset_label {m : AugFace J → V} {k : ℕ} {x : P J}
    (hx : ⊥ ∉ flag x) (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val)
    {b : AugFace J} (hb : b ∈ flag x)
    (hle : ∀ a ∈ flag x, a.val.card ≤ k → a.val.card ≤ b.val.card) :
    oldAt m k x ⊆ b.val := by
  intro v hv
  rcases mem_oldAt hv with ho | ⟨a, ha, hk, rfl⟩
  · exact x.property.2.2 b hb ho
  · exact le_label_of_card_le ha hb (hle a ha hk) (hm a (fun h => hx (h ▸ ha)))

private abbrev First (M : Set (AugFace J)) := {x : P J // firstColour M x}

/-- At an intermediate row, rank `k + 1` can be both added and retained. -/
private def migrate [Fintype V] {M : Set (AugFace J)} (m : AugFace J → V)
    (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val)
    (k l : ℕ) (hkl : k ≤ l) (hlk : l ≤ k + 1) : First M →o P J where
  toFun x := by
    let s := oldAt m l x.val
    let F := (flag x.val).filter (fun a => k < a.val.card)
    have hs : s = ∅ ∨ s ∈ J := by
      by_cases h : (flag x.val).Nonempty
      · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (flag x.val) (fun a => a.val.card) h
        exact augmented_downward b.property
          (oldAt_subset_label x.property.1 hm hb (fun a ha _ => hmax a ha))
      · have hF : flag x.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simpa [s, oldAt, hF, AugmentedFace] using (old x.val).property
    refine ⟨(⟨s, hs⟩, F), ?_, x.val.property.2.1.mono
      (fun _ ha => (Finset.mem_filter.mp ha).1), ?_⟩
    · rcases x.val.property.1 with ho | hf
      · left
        apply (augFace_ne_bot_iff _).mpr
        exact ((augFace_ne_bot_iff _).mp ho).mono Finset.subset_union_left
      · obtain ⟨a, ha⟩ := hf
        by_cases hr : k < a.val.card
        · exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨ha, hr⟩⟩
        · left
          apply (augFace_ne_bot_iff _).mpr
          exact ⟨m a, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨ha, (Nat.le_of_not_gt hr).trans hkl⟩))⟩
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      exact oldAt_subset_label x.property.1 hm hb'.1
        (fun _ _ hr => hr.trans (hlk.trans (Nat.succ_le_of_lt hb'.2)))
  monotone' := fun _ _ h =>
    ⟨Finset.union_subset_union h.1 (Finset.image_subset_image (Finset.filter_subset_filter _ h.2)),
      Finset.filter_subset_filter _ h.2⟩

private theorem migrate_fence [Fintype V] {M : Set (AugFace J)} (m : AugFace J → V)
    (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val) (k : ℕ) :
    EqvGen (· ≤ ·) (OrderEmbedding.subtype {x : P J | firstColour M x}).toOrderHom
      (migrate m hm k k le_rfl (Nat.le_succ k)) := by
  induction k with
  | zero =>
    have eq : migrate (M := M) m hm 0 0 le_rfl (Nat.le_succ 0) =
        (OrderEmbedding.subtype {x : P J | firstColour M x}).toOrderHom := by
      apply OrderHom.ext
      funext x
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change oldAt m 0 x.val = (old x.val).val
        apply Finset.union_eq_left.mpr
        intro v hv
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hv
        have hp := card_pos_of_mem_flag x.property.1 (Finset.mem_filter.mp ha).1
        have hl := (Finset.mem_filter.mp ha).2
        omega
      · exact Finset.filter_eq_self.mpr (fun _ ha => card_pos_of_mem_flag x.property.1 ha)
    rw [eq]
    exact .refl _
  | succ k ih =>
    let mid : First M →o P J := migrate m hm k (k + 1) (Nat.le_succ k) le_rfl
    refine .trans _ _ _ ih (.trans _ mid _ (.rel _ _ ?_) (.symm _ _ (.rel _ _ ?_)))
    · intro x
      refine ⟨Finset.union_subset_union le_rfl (Finset.image_subset_image ?_), le_rfl⟩
      exact Finset.monotone_filter_right _ (fun _ _ h => h.trans (Nat.le_succ k))
    · intro x
      exact ⟨le_rfl, Finset.monotone_filter_right _ (fun _ _ h => (Nat.le_succ k).trans_lt h)⟩

private def oldOnly : Face J →o P J where
  toFun a := ⟨(⟨a.val, Or.inr a.property⟩, ∅),
    Or.inl ((augFace_ne_bot_iff _).mpr (J.isRelLowerSet_faces a.property).1), by simp, by simp⟩
  monotone' := fun _ _ h => ⟨h, le_rfl⟩

private def migratedOld [Fintype V] {M : Set (AugFace J)} (m : AugFace J → V)
    (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val)
    (bound : ∀ a : AugFace J, a.val.card ≤ 4) : First M →o Face J where
  toFun x := by
    let y := migrate m hm 4 4 le_rfl (Nat.le_succ 4) x
    have he : flag y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (not_lt_of_ge (bound a)) (Finset.mem_filter.mp ha).2
    have hf : ¬ (flag y).Nonempty := by simp [he]
    have hn : old y ≠ ⊥ := y.property.1.resolve_right hf
    exact ⟨(old y).val, (old y).property.resolve_left (fun h => hn ((bot_iff _).mpr h))⟩
  monotone' := fun _ _ h => ((migrate m hm 4 4 le_rfl (Nat.le_succ 4)).monotone h).1

private theorem migratedOld_fence [Fintype V] {M : Set (AugFace J)} (m : AugFace J → V)
    (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val)
    (bound : ∀ a : AugFace J, a.val.card ≤ 4) :
    EqvGen (· ≤ ·) (OrderEmbedding.subtype {x : P J | firstColour M x}).toOrderHom
      (oldOnly.comp (migratedOld m hm bound)) := by
  have eq : migrate (M := M) m hm 4 4 le_rfl (Nat.le_succ 4) =
      oldOnly.comp (migratedOld m hm bound) := by
    apply OrderHom.ext
    funext x
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (not_lt_of_ge (bound a)) (Finset.mem_filter.mp ha).2
  rw [← eq]
  exact migrate_fence m hm 4

private def BlockDomain (B : Set (Face J)) : Set (Face J) :=
  {s | s.val.card ≤ 2 ∨ ∃ b ∈ B, s ≤ b}

private theorem migrated_class [Fintype V] {M : Set (AugFace J)} {B : Set (Face J)}
    (cover : ∀ a ∈ M, ∃ b ∈ B, a.val ⊆ b.val)
    (m : AugFace J → V) (hm : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ a.val)
    (hm' : ∀ a : AugFace J, a ≠ ⊥ → m a ∈ pair a ∧
      ∀ t ∈ M, t ≤ a → ∀ b ∈ B, t.val ⊆ b.val → m a ∈ b.val)
    (bound : ∀ a : AugFace J, a.val.card ≤ 4) (x : First M) :
    migratedOld m hm bound x ∈ BlockDomain B := by
  change (oldAt m 4 x.val).card ≤ 2 ∨ ∃ b ∈ B, oldAt m 4 x.val ⊆ b.val
  have hp {a : AugFace J} (ha : a ∈ flag x.val) : a ≠ ⊥ :=
    fun e => x.property.1 (e ▸ ha)
  rcases x.property.2 with ⟨e, he, hs, hF⟩ | hs | ⟨t, ht, htM⟩
  · left
    refine (Finset.card_le_card ?_).trans he
    intro v hv
    rcases mem_oldAt hv with ho | ⟨a, ha, _, rfl⟩
    · exact hs ho
    · exact hF a ha (hm' a (hp ha)).1
  · obtain ⟨b, hb, hsb⟩ := cover _ hs
    refine Or.inr ⟨b, hb, fun v hv => ?_⟩
    rcases mem_oldAt hv with ho | ⟨a, ha, _, rfl⟩
    · exact hsb ho
    · exact (hm' a (hp ha)).2 _ hs (x.val.property.2.2 a ha) b hb hsb
  · obtain ⟨b, hb, htb⟩ := cover t htM
    refine Or.inr ⟨b, hb, fun v hv => ?_⟩
    rcases mem_oldAt hv with ho | ⟨a, ha, _, rfl⟩
    · exact htb (x.val.property.2.2 t ht ho)
    · rcases chain_compare ha ht with hat | hta
      · exact htb (hat (hm a (hp ha)))
      · exact (hm' a (hp ha)).2 t htM hta b hb htb

private def BlockAbove (B : Set (Face J)) (s : Face J) : Prop :=
  ∃ b ∈ B, s ≤ b ∧ 2 ≤ s.val.card

private def raiseFace (B : Set (Face J)) (s : Face J) : Face J :=
  if h : BlockAbove B s then Classical.choose h else s

private theorem le_raise (B : Set (Face J)) (s : Face J) : s ≤ raiseFace B s := by
  unfold raiseFace
  split
  · next h => exact (Classical.choose_spec h).2.1
  · exact le_rfl

private theorem raise_kind (B : Set (Face J)) (s : BlockDomain B) :
    (raiseFace B s.val).val.card ≤ 2 ∧
      (2 ≤ (raiseFace B s.val).val.card → ∀ b ∈ B, ¬ raiseFace B s.val ≤ b) ∨
      raiseFace B s.val ∈ B := by
  by_cases h : BlockAbove B s.val
  · exact Or.inr (by simpa only [raiseFace, dite_eq_left h] using (Classical.choose_spec h).1)
  · rw [raiseFace, dite_eq_right h]
    have small : s.val.val.card ≤ 2 := by
      rcases s.property with hle | ⟨b, hb, hsb⟩
      · exact hle
      · by_contra! hlt
        exact h ⟨b, hb, hsb, by omega⟩
    exact Or.inl ⟨small, fun hr b hb hsb => h ⟨b, hb, hsb, hr⟩⟩

/-- Raising is monotone on the old endpoints, all of which are small or block-contained. -/
private def raiseBlock (B : Set (Face J)) (sep : Separate B) : BlockDomain B →o Face J where
  toFun a := raiseFace B a.val
  monotone' := by
    intro a b hab
    change a.val ≤ b.val at hab
    change raiseFace B a.val ≤ raiseFace B b.val
    by_cases ha : BlockAbove B a.val
    · obtain ⟨hc, hac, hra⟩ := Classical.choose_spec ha
      have hupper : ∃ d ∈ B, b.val ≤ d := by
        rcases b.property with hlow | h
        · have eq : a.val = b.val := Subtype.ext (Finset.eq_of_subset_of_card_le hab
            (hlow.trans hra))
          exact ⟨Classical.choose ha, hc, eq ▸ hac⟩
        · exact h
      obtain ⟨d, hd, hbd⟩ := hupper
      have hb : BlockAbove B b.val :=
        ⟨d, hd, hbd, hra.trans (Finset.card_le_card hab)⟩
      obtain ⟨he, hbe, _⟩ := Classical.choose_spec hb
      rw [raiseFace, dite_eq_left ha, raiseFace, dite_eq_left hb]
      exact (blocks_eq sep hc he hra hac (hab.trans hbe)).le
    · rw [raiseFace, dite_eq_right ha]
      exact hab.trans (le_raise B b.val)

private theorem raise_height (B : Set (Face J)) (sep : Separate B)
    (a b c : Set.range (raiseBlock B sep)) (hab : a < b) (hbc : b < c) : False := by
  have hab' : a.val.val.card < b.val.val.card := Finset.card_lt_card hab
  have hbc' : b.val.val.card < c.val.val.card := Finset.card_lt_card hbc
  have ha : 0 < a.val.val.card := Finset.card_pos.mpr (J.isRelLowerSet_faces a.val.property).1
  have hb : 2 ≤ b.val.val.card := by omega
  have hB (x : Set.range (raiseBlock B sep)) :
      x.val.val.card ≤ 2 ∧ (2 ≤ x.val.val.card → ∀ d ∈ B, ¬ x.val ≤ d) ∨ x.val ∈ B := by
    obtain ⟨s, hs⟩ := x.property
    rw [← hs]
    exact raise_kind B s
  have hc : c.val ∈ B := (hB c).resolve_left (by omega)
  rcases hB b with ⟨_, hu⟩ | hm
  · exact hu hb c.val hc hbc.le
  · exact hbc.ne (Subtype.ext (blocks_eq sep hm hc hb le_rfl hbc.le))

/-- The first relative derived cone of the original base has a stable
categorical two-cover if deleting the marked triangles and tetrahedra leaves
a forest. Marks are contained in old blocks whose pairwise intersections
have at most one vertex. Both the marks and the blocks may be empty. -/
theorem two_cover_of_marked_upper_forest [Fintype V] {o : V} (fresh : Fresh o J)
    (M : Set (AugFace J)) (B : Set (Face J))
    (dim : ∀ a ∈ J, a.card ≤ 4)
    (high : ∀ a ∈ M, 3 ≤ a.val.card)
    (covered : ∀ a ∈ M, ∃ b ∈ B, a.val ⊆ b.val)
    (separated : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b.val ∩ c.val).card ≤ 1)
    (forest : (upperIncidence J M).IsAcyclic) :
    let T := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision T (depth + 2)).1
      (finiteSpaceSubdivision T (depth + 2)).2 2 := by
  let : Nonempty V := ⟨o⟩
  have bound (a : AugFace J) : a.val.card ≤ 4 := by
    rcases a.property with he | hJ
    · simp [he]
    · exact dim _ hJ
  obtain ⟨m, hm⟩ := exists_anchors M B high bound covered separated
  have mem (a : AugFace J) (ha : a ≠ ⊥) : m a ∈ a.val := (pair_spec a).1 (hm a ha).1
  let endpoint : First M →o BlockDomain B :=
    ⟨fun x => ⟨migratedOld m mem bound x, migrated_class covered m mem hm bound x⟩,
      (migratedOld m mem bound).monotone⟩
  let rise := raiseBlock B separated
  let raised := rise.comp endpoint
  let Q := Set.range raised
  let param : First M →o Q :=
    ⟨fun x => ⟨raised x, ⟨x, rfl⟩⟩, raised.monotone⟩
  let rangeIn (x : Q) : Set.range rise :=
    ⟨x.val, by
      obtain ⟨y, hy⟩ := x.property
      exact ⟨endpoint y, hy⟩⟩
  let back : Q →o P J := oldOnly.comp (OrderEmbedding.subtype Q).toOrderHom
  have red : EqvGen (· ≤ ·) (OrderEmbedding.subtype {x : P J | firstColour M x}).toOrderHom
      (back.comp param) := by
    refine .trans _ _ _ (migratedOld_fence m mem bound) (.rel _ _ (fun x => ?_))
    exact oldOnly.monotone (le_raise B (endpoint x).val)
  have comparableForest : (comparabilityGraph (UnmarkedUpper J M)).IsAcyclic :=
    upperIncidence_eq bound ▸ forest
  obtain ⟨apex, blue⟩ := secondColour_categorical M high bound comparableForest
  let K := relativeDerived (cone o J) J
  let e := coneFaceIso fresh
  let colour (x : Face K) : Bool := decide (firstColour M (e x))
  let redIn : {x : Face K // colour x = true} →o First M :=
    ⟨fun x => ⟨e x.val, of_decide_eq_true x.property⟩, fun _ _ h => e.monotone h⟩
  let blueIn : {x : Face K // (!colour x) = true} →o {x : P J | ¬ firstColour M x} :=
    ⟨fun x => ⟨e x.val, by
      intro hx
      have he : colour x.val = true := decide_eq_true hx
      have hb := x.property
      simp [he] at hb⟩, fun _ _ h => e.monotone h⟩
  let fromPair : P J →o Face K := ⟨e.symm, e.symm.monotone⟩
  let lowPre := param.comp redIn
  let lowPost := fromPair.comp back
  let highPre : {x : Face K // (!colour x) = true} →o Fin 1 := OrderHom.const _ 0
  let highPost : Fin 1 →o Face K := OrderHom.const _ (e.symm apex)
  have liftFence {S : Set (P J)} {U : Set (Face K)} (into : U →o S)
      (hi : ∀ x : U, (into x).val = e x.val)
      {f : S →o P J}
      (hf : EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom f) :
      EqvGen (· ≤ ·) (OrderEmbedding.subtype U).toOrderHom (fromPair.comp (f.comp into)) := by
    have first : fromPair.comp ((OrderEmbedding.subtype S).toOrderHom.comp into) =
        (OrderEmbedding.subtype U).toOrderHom := by
      apply OrderHom.ext
      funext x
      change e.symm (into x).val = x.val
      rw [hi x, e.symm_apply_apply]
    rw [← first]
    exact map_fence (fun g => fromPair.comp (g.comp into))
      (fun _ _ h => .rel _ _ (fun x => fromPair.monotone (OrderHom.le_def.mp h (into x)))) hf
  let : ContractibleSpace (@Space _ (Classical.decEq _) K) :=
    transportContractibility _ _ _
      (D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization.contractibleSpace_relativeCone o J)
  exact hasCategoricalCover_of_height_two_factors K colour lowPre lowPost highPre highPost
    (liftFence redIn (fun _ => rfl) red) (liftFence blueIn (fun _ => rfl) blue)
    (fun {a b c} h₁ h₂ => raise_height B separated (rangeIn a) (rangeIn b) (rangeIn c) h₁ h₂)
    (by
      intro a b _ hab _
      exact (ne_of_lt hab) (Subsingleton.elim a b))

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeMarkedUpperForest
