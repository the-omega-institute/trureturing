/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeStableCategoryOne
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeStableCategoryOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stable category one of the relative cone characterizes reduction to a discrete base. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase

/-! Omega original. Stable category one for the first relative derived cone
with its given base retained. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeStableCategoryOne

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (AugmentedFace Fresh augmented_downward)
open BarycentricGraphDistance (Face Vertex)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open HalesJewettCategoricalCover (hasCategoricalCover_one_iff)
open RelativeConeDominatedBase
open RelativeConeFacePartition
open SupportedVertexFold (Delete)
open Relation (EqvGen ReflTransGen)
open private mapCone live_iff from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase
open private fenceOfCategoricalSplit from D5.S3.Topology.StableCategory.HalesJewettCategoricalCover
open private pullback_cover from D5.S3.Topology.StableCategory.UnrestrictedFactorPowers
open private lift_order_factors from
  D5.S3.Topology.StableCategory.FacetIntersections.FacetIntersectionCover

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

local instance augFaceBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

private theorem one_cover_of_discrete (fresh : Fresh o J)
    (discrete : ∀ F ∈ J, (F : Finset V).card ≤ 1) : ConeCoverAt o J 0 1 := by
  change HasCategoricalCover (ConePoset o J) 1
  let U : Set (ConeFace (AugFace J)) := Set.univ
  have cardinality (a : AugFace J) : a.val.card ≤ 1 := by
    rcases a.property with ha | ha
    · simp [ha]
    · exact discrete _ ha
  have small (a b : AugFace J) (ha : a ≠ ⊥) (hab : a ≤ b) : a = b :=
    Subtype.ext (Finset.eq_of_subset_of_card_le hab
      ((cardinality b).trans (Finset.card_pos.mpr ((live_iff a).mp ha))))
  have categorical : Categorical U := by
    refine ⟨apexFace, ?_⟩
    rw [← diagonal_identity U]
    exact diagonal_to_apex (identityRow U) small
  let iso := coneFaceIso fresh
  let embed : ConePoset o J →o U :=
    ⟨fun s => ⟨iso s, Set.mem_univ _⟩, fun _ _ h => iso.monotone h⟩
  exact hasCategoricalCover_one_iff.mpr
    (fenceOfCategoricalSplit embed iso.symm.toOrderEmbedding.toOrderHom
      iso.symm_apply_apply categorical)

private def nonisolatedSupport (J : PreAbstractSimplicialComplex V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ F : Face J, v ∈ F.val ∧ ∃ w ∈ F.val, w ≠ v)

private theorem mem_nonisolatedSupport {v : V} :
    v ∈ nonisolatedSupport J ↔ ∃ F : Face J, v ∈ F.val ∧ ∃ w ∈ F.val, w ≠ v := by
  simp [nonisolatedSupport]

private theorem face_subset_nonisolated {F : Finset V} {v : V} (hF : F ∈ J)
    (hv : v ∈ F) (hs : v ∈ nonisolatedSupport J) : F ⊆ nonisolatedSupport J := by
  intro w hw
  by_cases h : w = v
  · simpa only [h] using hs
  · exact mem_nonisolatedSupport.mpr ⟨⟨F, hF⟩, hw, v, hv, Ne.symm h⟩

/-- The projection intersects old and exterior supports with the nonisolated
vertices. It uses the apex to keep an isolated old singleton's image nonempty. -/
private theorem retract_nonisolated (fresh : Fresh o J) :
    let D := baseOn J (nonisolatedSupport J)
    ∃ project : ConePoset o J →o ConePoset o D,
    ∃ embed : ConePoset o D →o ConePoset o J,
      project.comp embed = OrderHom.id := by
  let S := nonisolatedSupport J
  let D := baseOn J S
  let projectLabels : AugFace J →o AugFace D :=
    ⟨fun s => ⟨s.val ∩ S, by
        rcases augmented_downward s.property
          (Finset.inter_subset_left (s₁ := s.val) (s₂ := S))
          with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, Finset.inter_subset_right⟩⟩,
      fun _ _ h => Finset.inter_subset_inter_right h⟩
  let embedLabels : AugFace D →o AugFace J :=
    ⟨fun s => ⟨s.val, s.property.imp id (fun h => h.1)⟩, fun _ _ h => h⟩
  have embedLive (s : AugFace D) (hs : s ≠ ⊥) : embedLabels s ≠ ⊥ :=
    (live_iff _).mpr ((live_iff s).mp hs)
  have embedSupported (s : AugFace D) : (embedLabels s).val ⊆ S := by
    rcases s.property with h | h
    · change s.val ⊆ S
      simp [h]
    · exact h.2
  have keep (s : AugFace J) (hs : s.val ⊆ S) : (projectLabels s).val = s.val :=
    Finset.inter_eq_left.mpr hs
  have discard (s : AugFace J) (hs : ¬ s.val ⊆ S) : projectLabels s = ⊥ := by
    apply Subtype.ext
    change s.val ∩ S = ∅
    by_contra h
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨hvs, hvS⟩ := Finset.mem_inter.mp hv
    have hF := s.property.resolve_left (Finset.Nonempty.ne_empty ⟨v, hvs⟩)
    exact hs (face_subset_nonisolated hF hvs hvS)
  let imageFlag (s : ConeFace (AugFace J)) := (flag s).image projectLabels
  let projectFlag (s : ConeFace (AugFace J)) :=
    if (old s).val ⊆ S then imageFlag s else insert ⊥ (imageFlag s)
  let project : ConeFace (AugFace J) →o ConeFace (AugFace D) := {
    toFun := fun s => by
      refine ⟨(projectLabels (old s), projectFlag s), ?_, ?_, ?_⟩
      · by_cases hs : (old s).val ⊆ S
        · simp only [projectFlag, ite_eq_left hs]
          exact s.property.1.imp
            (fun h => (live_iff _).mpr (by
              rw [keep (old s) hs]
              exact (live_iff _).mp h))
            (fun h => h.image projectLabels)
        · exact Or.inr (by simp [projectFlag, hs])
      · have chain : IsChain (· ≤ ·) (imageFlag s : Set (AugFace D)) := by
          change IsChain (· ≤ ·) (↑((flag s).image projectLabels) : Set (AugFace D))
          rw [Finset.coe_image]
          exact s.property.2.1.image projectLabels
        by_cases hs : (old s).val ⊆ S
        · simpa only [projectFlag, ite_eq_left hs] using chain
        · simp only [projectFlag, ite_eq_right hs]
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Or.inl bot_le
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact Or.inr bot_le
          exact chain ha hb hab
      · intro b hb
        by_cases hs : (old s).val ⊆ S
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
            (show b ∈ imageFlag s by simpa only [projectFlag, ite_eq_left hs] using hb)
          exact projectLabels.monotone (s.property.2.2 a ha)
        · rw [discard (old s) hs]
          exact bot_le,
    monotone' := by
      intro a b hab
      refine ⟨projectLabels.monotone hab.1, ?_⟩
      have images : imageFlag a ⊆ imageFlag b := Finset.image_subset_image hab.2
      change projectFlag a ⊆ projectFlag b
      by_cases hb : (old b).val ⊆ S
      · have ha : (old a).val ⊆ S :=
          (show (old a).val ⊆ (old b).val from hab.1).trans hb
        simpa only [projectFlag, ite_eq_left hb, ite_eq_left ha] using images
      · by_cases ha : (old a).val ⊆ S
        · simpa only [projectFlag, ite_eq_left ha, ite_eq_right hb] using
            images.trans (Finset.subset_insert ⊥ (imageFlag b))
        · simpa only [projectFlag, ite_eq_right ha, ite_eq_right hb] using
            Finset.insert_subset_insert ⊥ images }
  let embed := mapCone embedLabels embedLive
  have fixed (s : AugFace D) : projectLabels (embedLabels s) = s :=
    Subtype.ext (keep _ (embedSupported s))
  have split (s : ConeFace (AugFace D)) : project (embed s) = s := by
    apply Subtype.ext
    apply Prod.ext
    · exact fixed (old s)
    · change projectFlag (embed s) = flag s
      rw [show projectFlag (embed s) = imageFlag (embed s) from
        ite_eq_left (embedSupported (old s))]
      change ((flag s).image embedLabels).image projectLabels = flag s
      rw [Finset.image_image]
      simpa only [Finset.image_id] using
        (Finset.image_congr (s := flag s) (f := projectLabels ∘ embedLabels) (g := id)
          (fun a _ => fixed a))
  let big := coneFaceIso fresh
  let small := coneFaceIso (J := D) (o := o) (fun F hF => fresh F hF.1)
  refine ⟨small.symm.toOrderEmbedding.toOrderHom.comp
      (project.comp big.toOrderEmbedding.toOrderHom),
    big.symm.toOrderEmbedding.toOrderHom.comp
      (embed.comp small.toOrderEmbedding.toOrderHom), ?_⟩
  apply OrderHom.ext
  funext s
  change small.symm (project (big (big.symm (embed (small s))))) = s
  rw [big.apply_symm_apply, split, small.symm_apply_apply]

private theorem discrete_of_one_cover_of_undominated (fresh : Fresh o J)
    (undominated : ∀ (a : Vertex J) (w : V),
      (∀ F ∈ J, a.val ∈ F → insert w F ∈ J) → w = a.val)
    (depth : ℕ) (cover : ConeCoverAt o J depth 1) :
    ∀ F ∈ J, (F : Finset V).card ≤ 1 := by
  intro F hF
  by_contra h
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
  let D := baseOn J (nonisolatedSupport J)
  have hvS := mem_nonisolatedSupport.mpr ⟨⟨F, hF⟩, hv, w, hw, Ne.symm hvw⟩
  have a : Vertex D := ⟨v,
    ⟨(J.isRelLowerSet_faces hF).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty _), Finset.singleton_subset_iff.mpr hvS⟩⟩
  have survives (b : Vertex D) : b.val ∈ nonisolatedSupport J :=
    Finset.singleton_subset_iff.mp b.property.2
  have noDomination (b : Vertex D) (p : V)
      (hp : ∀ G ∈ D, b.val ∈ G → insert p G ∈ D) : p = b.val := by
    apply undominated (⟨b.val, b.property.1⟩ : Vertex J) p
    intro G hG hb
    exact (hp G ⟨hG, face_subset_nonisolated hG hb (survives b)⟩ hb).1
  have nonisolated (b : Vertex D) :
      ∃ G : Face D, b.val ∈ G.val ∧ ∃ p ∈ G.val, p ≠ b.val := by
    obtain ⟨G, hb, p, hp, hne⟩ := mem_nonisolatedSupport.mp (survives b)
    exact ⟨⟨G.val, G.property, face_subset_nonisolated G.property hb (survives b)⟩,
      hb, p, hp, hne⟩
  obtain ⟨project, embed, split⟩ := retract_nonisolated fresh
  have fence : EqvGen (· ≤ ·) (OrderHom.id : ConePoset o D →o ConePoset o D)
      (project.comp embed) := by
    rw [split]
    exact .refl _
  obtain ⟨i, p, lifted⟩ := lift_order_factors embed project fence depth
  let : PartialOrder (finiteSpaceSubdivision (ConePoset o J) depth).1 :=
    (finiteSpaceSubdivision (ConePoset o J) depth).2
  let : PartialOrder (finiteSpaceSubdivision (ConePoset o D) depth).1 :=
    (finiteSpaceSubdivision (ConePoset o D) depth).2
  have restricted : ConeCoverAt o D depth 1 := pullback_cover i p lifted cover
  exact (by decide : ¬ 2 ≤ 1) (cover_lower_of_nontrivial_undominated_base (J := D)
    (fun G hG => fresh G hG.1) noDomination nonisolated a depth 1 restricted)

omit [Fintype V] in
private theorem exists_terminal_support (J : PreAbstractSimplicialComplex V) (S : Finset V) :
    ∃ T, ReflTransGen (Delete J) S T ∧ ∀ U, ¬ Delete J T U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ T, Delete J S T
    · obtain ⟨T, step⟩ := h
      have smaller : T ⊂ S := by
        obtain ⟨v, _, hv, _, _, rfl, _⟩ := step
        exact Finset.erase_ssubset hv
      obtain ⟨U, rest, terminal⟩ := ih T smaller
      exact ⟨U, (ReflTransGen.single step).trans rest, terminal⟩
    · exact ⟨S, .refl, fun T step => h ⟨T, step⟩⟩

/-- The first relative derived cone retaining a given finite base has a
one-piece categorical cover at some ordinary subdivision depth exactly when
dominated old-vertex deletions can reduce the base to a discrete complex. -/
theorem stable_category_one_iff_deletions_to_discrete [dec : DecidableEq V]
    (fresh : Fresh o J) :
    (∃ depth, ConeCoverAt o J depth 1) ↔
      ∃ T, ReflTransGen (@Delete V dec J) Finset.univ T ∧
        ∀ F ∈ baseOn J T, (F : Finset V).card ≤ 1 := by
  have sameDec : dec = Classical.decEq V := Subsingleton.elim _ _
  subst dec
  have original : baseOn J Finset.univ = J := by
    apply le_antisymm
    · exact fun _ hF => hF.1
    · exact fun _ hF => ⟨hF, Finset.subset_univ _⟩
  constructor
  · rintro ⟨depth, cover⟩
    obtain ⟨T, steps, terminal⟩ := exists_terminal_support J Finset.univ
    have undominated (a : Vertex (baseOn J T)) (w : V)
        (hw : ∀ F ∈ baseOn J T, a.val ∈ F → insert w F ∈ baseOn J T) : w = a.val := by
      by_contra hne
      have haT := Finset.singleton_subset_iff.mp a.property.2
      have hwT := (hw {a.val} a.property (Finset.mem_singleton_self _)).2
        (Finset.mem_insert_self _ _)
      exact terminal (T.erase a.val)
        ⟨a.val, w, haT, hwT, hne, rfl, fun F hF hFT ha => (hw F ⟨hF, hFT⟩ ha).1⟩
    rw [← original] at cover
    exact ⟨T, steps, discrete_of_one_cover_of_undominated (fun F hF => fresh F hF.1)
      undominated depth ((coneCoverAt_iff_of_deletions fresh steps depth 1).mp cover)⟩
  · rintro ⟨T, steps, discrete⟩
    have cover := (coneCoverAt_iff_of_deletions fresh steps 0 1).mpr
      (one_cover_of_discrete (fun F hF => fresh F hF.1) discrete)
    rw [original] at cover
    exact ⟨0, cover⟩

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeStableCategoryOne
