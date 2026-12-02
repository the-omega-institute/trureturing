/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dominated base deletions preserve relative-cone categorical cover sizes at every ordinary depth. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.RelativeConeRigidity
import D5.S3.Topology.StableCategory.CappedCycleTree
import D5.S3.Topology.StableCategory.FacetIntersections.FacetIntersectionCover
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import D5.S3.Topology.StableCategory.SupportedVertexFold

/-! Omega original. Dominated deletions of the retained base of a relative derived cone. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh augmented_downward cone deletion)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open RelativeDerivedContiguity (relativeDerived retainedBase retainedBase_le)
open BarycentricGraphDistance (Vertex)
open BarycentricBaseRigidity (MaximalFaceCriterion)
open StableRigidLower (cover_lower_of_rigid_subcomplex)
open RelativeConeRigidity (relative_cone_maximal_face_criterion)
open RelativeConeFacePartition
open SupportedVertexFold (Delete)
open Relation (EqvGen ReflTransGen)
open private mem_retainedBase_iff from D5.S3.Topology.RelativeDerivedContiguity
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private pullback_cover from D5.S3.Topology.StableCategory.UnrestrictedFactorPowers
open private lift_order_factors from
  D5.S3.Topology.StableCategory.FacetIntersections.FacetIntersectionCover

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

private def mapCone {A B : Type} [PartialOrder A] [PartialOrder B] [OrderBot A]
    [OrderBot B] (f : A →o B) (live : ∀ a, a ≠ ⊥ → f a ≠ ⊥) :
    ConeFace A →o ConeFace B where
  toFun s := by
    refine ⟨(f (old s), (flag s).image f), ?_, ?_, ?_⟩
    · exact s.property.1.imp (live _) (fun h => h.image f)
    · rw [Finset.coe_image]
      exact s.property.2.1.image f
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact f.monotone (s.property.2.2 a ha)
  monotone' := fun _ _ h => ⟨f.monotone h.1, Finset.image_subset_image h.2⟩

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o x y : V}

local instance augFaceBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

omit [Fintype V] in
private theorem live_iff (s : AugFace J) : s ≠ ⊥ ↔ s.val.Nonempty := by
  constructor
  · intro h
    exact Finset.nonempty_iff_ne_empty.mpr (fun he => h (Subtype.ext he))
  · intro h he
    exact h.ne_empty (congrArg Subtype.val he)

/-- The face poset of the repository's relative derived cone, with its original base. -/
abbrev ConePoset (o : V) (J : PreAbstractSimplicialComplex V) :=
  Face (relativeDerived (cone o J) J)

/-- A categorical lower cover of the specified size at the specified subdivision. -/
abbrev ConeCoverAt (o : V) (J : PreAbstractSimplicialComplex V) (depth k : ℕ) : Prop :=
  let P := finiteSpaceSubdivision (ConePoset o J) depth
  @HasCategoricalCover P.1 P.2 k

/-- The literal deleted cone embeds in the original cone by keeping the old and
exterior labels. The projection adjoins the dominator on incident supports, then
erases the deleted vertex. Both fences take place in the original cone. -/
theorem fenced_retract_of_dominated_vertex (fresh : Fresh o J) (hne : y ≠ x)
    (enlarge : ∀ F ∈ J, x ∈ F → insert y F ∈ J) :
    ∃ project : ConePoset o J →o ConePoset o (deletion J x),
    ∃ embed : ConePoset o (deletion J x) →o ConePoset o J,
    ∃ middle : ConePoset o J →o ConePoset o J,
      project.comp embed = OrderHom.id ∧
      EqvGen (· ≤ ·) OrderHom.id middle ∧ EqvGen (· ≤ ·) (embed.comp project) middle := by
  let D := deletion J x
  let adjoin (s : Finset V) := if x ∈ s then insert y s else s
  have leAdjoin (s : Finset V) : s ⊆ adjoin s := by
    by_cases h : x ∈ s
    · simpa only [adjoin, ite_eq_left h] using Finset.subset_insert y s
    · simpa only [adjoin, ite_eq_right h] using Finset.Subset.refl s
  have adjoinMono : Monotone adjoin := by
    intro s t h
    by_cases hx : x ∈ s
    · simpa only [adjoin, ite_eq_left hx, ite_eq_left (h hx)] using Finset.insert_subset_insert y h
    · simpa only [adjoin, ite_eq_right hx] using h.trans (leAdjoin t)
  have adjoinFace (s : AugFace J) : AugmentedFace J (adjoin s.val) := by
    by_cases hx : x ∈ s.val
    · exact Or.inr (by
        rw [show adjoin s.val = insert y s.val by simp only [adjoin, ite_eq_left hx]]
        exact enlarge _ (s.property.resolve_left (Finset.Nonempty.ne_empty ⟨x, hx⟩)) hx)
    · simpa only [adjoin, ite_eq_right hx] using s.property
  let up : AugFace J →o AugFace J :=
    ⟨fun s => ⟨adjoin s.val, adjoinFace s⟩, fun _ _ h => adjoinMono h⟩
  have upLive (s : AugFace J) (hs : s ≠ ⊥) : up s ≠ ⊥ :=
    (live_iff _).mpr (((live_iff _).mp hs).mono (leAdjoin s.val))
  have erasedLive (s : AugFace J) (hs : s.val.Nonempty) : ((adjoin s.val).erase x).Nonempty := by
    by_cases hx : x ∈ s.val
    · rw [show adjoin s.val = insert y s.val by simp only [adjoin, ite_eq_left hx]]
      exact ⟨y, Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_self _ _⟩⟩
    · simpa only [adjoin, ite_eq_right hx, Finset.erase_eq_of_notMem hx] using hs
  let retractLabels : AugFace J →o AugFace D :=
    ⟨fun s => ⟨(adjoin s.val).erase x, by
        rcases augmented_downward (adjoinFace s) (Finset.erase_subset x (adjoin s.val)) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, Finset.notMem_erase _ _⟩⟩,
      fun _ _ h => Finset.erase_subset_erase x (adjoinMono h)⟩
  let embedLabels : AugFace D →o AugFace J :=
    ⟨fun s => ⟨s.val, s.property.imp id (fun h => h.1)⟩, fun _ _ h => h⟩
  have retractLive (s : AugFace J) (hs : s ≠ ⊥) : retractLabels s ≠ ⊥ :=
    (live_iff _).mpr (erasedLive s ((live_iff _).mp hs))
  have embedLive (s : AugFace D) (hs : s ≠ ⊥) : embedLabels s ≠ ⊥ :=
    (live_iff _).mpr ((live_iff s).mp hs)
  have fixed (s : AugFace D) : retractLabels (embedLabels s) = s := by
    have hx : x ∉ s.val := by
      rcases s.property with h | h
      · simp [h]
      · exact h.2
    apply Subtype.ext
    change (adjoin s.val).erase x = s.val
    simp only [adjoin, ite_eq_right hx, Finset.erase_eq_of_notMem hx]
  let U : Set (ConeFace (AugFace J)) := Set.univ
  let upRow : LabelRow U := ⟨up, fun s hs => upLive (old s.val) hs⟩
  let downRow : LabelRow U :=
    ⟨embedLabels.comp retractLabels, fun s hs => embedLive _ (retractLive _ hs)⟩
  let rank (s : AugFace J) := s.val.card
  have strictRank : StrictMono rank := fun _ _ h => Finset.card_lt_card h
  have bound (s : AugFace J) : rank s ≤ Fintype.card V := Finset.card_le_univ _
  have first : EqvGen (· ≤ ·) (diagonal (identityRow U)) (diagonal upRow) :=
    diagonal_fence rank strictRank (Fintype.card V) bound
      (.rel _ _ (fun s => leAdjoin s.val))
  have second : EqvGen (· ≤ ·) (diagonal downRow) (diagonal upRow) :=
    diagonal_fence rank strictRank (Fintype.card V) bound
      (.rel _ _ (fun s => Finset.erase_subset x (adjoin s.val)))
  let asUniv : ConeFace (AugFace J) →o U := ⟨fun s => ⟨s, Set.mem_univ s⟩, fun _ _ h => h⟩
  let p := mapCone retractLabels retractLive
  let i := mapCone embedLabels embedLive
  have split (s : ConeFace (AugFace D)) : p (i s) = s := by
    apply Subtype.ext
    apply Prod.ext
    · exact fixed (old s)
    · change ((flag s).image embedLabels).image retractLabels = flag s
      rw [Finset.image_image]
      simpa only [Finset.image_id] using
        (Finset.image_congr (s := flag s) (f := retractLabels ∘ embedLabels) (g := id)
          (fun a _ => fixed a))
  have lower (s : ConeFace (AugFace J)) : diagonal downRow (asUniv s) = i (p s) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (flag s).image (embedLabels ∘ retractLabels) =
        ((flag s).image retractLabels).image embedLabels
      rw [Finset.image_image]
  let big := coneFaceIso fresh
  let small := coneFaceIso (J := D) (o := o) (fun F hF => fresh F hF.1)
  let forward := big.toOrderEmbedding.toOrderHom
  let back := big.symm.toOrderEmbedding.toOrderHom
  let project := small.symm.toOrderEmbedding.toOrderHom.comp (p.comp forward)
  let embed := back.comp (i.comp small.toOrderEmbedding.toOrderHom)
  let transport (f : U →o ConeFace (AugFace J)) : ConePoset o J →o ConePoset o J :=
    back.comp (f.comp (asUniv.comp forward))
  have transportFence {a b : U →o ConeFace (AugFace J)} (h : EqvGen (· ≤ ·) a b) :
      EqvGen (· ≤ ·) (transport a) (transport b) :=
    map_fence transport (fun _ _ hle =>
      .rel _ _ (fun s => big.symm.monotone ((OrderHom.le_def.mp hle) (asUniv (big s))))) h
  have start : transport (diagonal (identityRow U)) = OrderHom.id := by
    rw [diagonal_identity]
    apply OrderHom.ext
    funext s
    exact big.symm_apply_apply s
  have finish : transport (diagonal downRow) = embed.comp project := by
    apply OrderHom.ext
    funext s
    change big.symm (diagonal downRow (asUniv (big s))) =
      big.symm (i (small (small.symm (p (big s)))))
    rw [lower, small.apply_symm_apply]
  refine ⟨project, embed, transport (diagonal upRow), ?_, ?_, ?_⟩
  · apply OrderHom.ext
    funext s
    change small.symm (p (big (big.symm (i (small s))))) = s
    rw [big.apply_symm_apply, split, small.symm_apply_apply]
  · simpa only [start] using transportFence first
  · simpa only [finish] using transportFence second

private theorem cover_iff_of_fenced_retract {P Q : Type} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (project : P →o Q) (embed : Q →o P)
    (split : project.comp embed = OrderHom.id)
    (fence : EqvGen (· ≤ ·) OrderHom.id (embed.comp project)) (depth k : ℕ) :
    let A := finiteSpaceSubdivision P depth
    let B := finiteSpaceSubdivision Q depth
    @HasCategoricalCover A.1 A.2 k ↔ @HasCategoricalCover B.1 B.2 k := by
  have reverse : EqvGen (· ≤ ·) (OrderHom.id : Q →o Q) (project.comp embed) := by
    rw [split]
    exact .refl _
  obtain ⟨p, i, hp⟩ := lift_order_factors project embed fence depth
  obtain ⟨j, q, hq⟩ := lift_order_factors embed project reverse depth
  letI : PartialOrder (finiteSpaceSubdivision P depth).1 := (finiteSpaceSubdivision P depth).2
  letI : PartialOrder (finiteSpaceSubdivision Q depth).1 := (finiteSpaceSubdivision Q depth).2
  exact ⟨pullback_cover j q hq, pullback_cover p i hp⟩

/-- Every ordinary subdivision has exactly the same possible indexed cover
sizes after a dominated base deletion, including at depth zero. -/
theorem coneCoverAt_iff_of_dominated_vertex (fresh : Fresh o J) (hne : y ≠ x)
    (enlarge : ∀ F ∈ J, x ∈ F → insert y F ∈ J) (depth k : ℕ) :
    ConeCoverAt o J depth k ↔ ConeCoverAt o (deletion J x) depth k := by
  obtain ⟨p, i, _, split, first, second⟩ := fenced_retract_of_dominated_vertex fresh hne enlarge
  exact cover_iff_of_fenced_retract p i split (.trans _ _ _ first (.symm _ _ second)) depth k

/-- The induced base on a support of the original vertex labels. -/
def baseOn (J : PreAbstractSimplicialComplex V) (S : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {F | F ∈ J ∧ F ⊆ S}
  isRelLowerSet_faces := by
    rintro F ⟨hF, hFS⟩
    obtain ⟨hne, hdown⟩ := J.isRelLowerSet_faces hF
    exact ⟨hne, fun _ hGF hG => ⟨hdown hGF hG, hGF.trans hFS⟩⟩

omit [Fintype V] in
private theorem baseOn_erase (J : PreAbstractSimplicialComplex V) (S : Finset V) (x : V) :
    baseOn J (S.erase x) = deletion (baseOn J S) x := by
  apply le_antisymm
  · rintro F ⟨hF, hFS⟩
    exact ⟨⟨hF, hFS.trans (Finset.erase_subset _ _)⟩, fun hx => (Finset.mem_erase.mp (hFS hx)).1 rfl⟩
  · rintro F ⟨⟨hF, hFS⟩, hx⟩
    exact ⟨hF, fun v hv =>
      Finset.mem_erase.mpr ⟨fun he => hx (he ▸ hv), hFS hv⟩⟩

private theorem coneCoverAt_iff_of_delete {S T : Finset V}
    (fresh : Fresh o J) (step : Delete J S T) (depth k : ℕ) :
    ConeCoverAt o (baseOn J S) depth k ↔ ConeCoverAt o (baseOn J T) depth k := by
  obtain ⟨x, y, _, hy, hne, rfl, enlarge⟩ := step
  rw [baseOn_erase]
  exact coneCoverAt_iff_of_dominated_vertex (J := baseOn J S)
    (fun F hF => fresh F hF.1) hne
    (fun F hF hx => ⟨enlarge F hF.1 hF.2 hx, Finset.insert_subset hy hF.2⟩) depth k

/-- A supported dominated deletion sequence preserves all indexed cover sizes. -/
theorem coneCoverAt_iff_of_deletions {S T : Finset V} {dec : DecidableEq V}
    (fresh : Fresh o J) (steps : ReflTransGen (@Delete V dec J) S T) (depth k : ℕ) :
    ConeCoverAt o (baseOn J S) depth k ↔ ConeCoverAt o (baseOn J T) depth k := by
  have sameDec : dec = Classical.decEq V := Subsingleton.elim _ _
  rw [sameDec] at steps
  induction steps with
  | refl => exact Iff.rfl
  | tail _ step ih => exact ih.trans (coneCoverAt_iff_of_delete fresh step depth k)

private theorem two_cover_of_card_le_three (fresh : Fresh o J)
    (bound : ∀ F ∈ J, (F : Finset V).card ≤ 3) :
    ∃ depth : ℕ, ConeCoverAt o J (depth + 2) 2 := by
  have face (s : UpperBase J) : s.val.val ∈ J := (upperBaseInclusion J s).property
  have card (s : UpperBase J) : s.val.val.card = 3 :=
    le_antisymm (bound _ (face s)) s.property
  have hasVertex (s : UpperBase J) : s.val.val.Nonempty := (J.isRelLowerSet_faces (face s)).1
  let vertex (s : UpperBase J) := Classical.choose (hasVertex s)
  have contained (s : UpperBase J) : ({vertex s} : Finset V) ⊆ s.val.val :=
    Finset.singleton_subset_iff.mpr (Classical.choose_spec (hasVertex s))
  let select : UpperBase J →o Face J :=
    ⟨fun s => ⟨{vertex s}, (J.isRelLowerSet_faces (face s)).2 (contained s)
        (Finset.singleton_nonempty _)⟩, by
      intro a b hab
      have he : a = b := Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le hab
        ((card b).le.trans (card a).ge)))
      subst b
      exact le_rfl⟩
  have down : select ≤ upperBaseInclusion J := fun s => contained s
  exact two_cover_of_upper_base_fence fresh select (.symm _ _ (.rel _ _ down))
    (fun s => Finset.card_singleton (vertex s))

/-- Q6.3 for the original-base cone when a supported dominated deletion sequence
ends in a base of dimension at most two. -/
theorem two_cover_of_deletions_to_dimension_two {S T : Finset V} {dec : DecidableEq V}
    (fresh : Fresh o J) (supported : ∀ F ∈ J, F ⊆ S)
    (steps : ReflTransGen (@Delete V dec J) S T)
    (bound : ∀ F ∈ J, F ⊆ T → (F : Finset V).card ≤ 3) :
    ∃ depth : ℕ, ConeCoverAt o J (depth + 2) 2 := by
  have original : baseOn J S = J := by
    apply le_antisymm
    · intro F hF
      exact hF.1
    · intro F hF
      exact ⟨hF, supported F hF⟩
  obtain ⟨depth, cover⟩ := two_cover_of_card_le_three (J := baseOn J T)
    (fun F hF => fresh F hF.1) (fun F hF => bound F hF.1 hF.2)
  have transfer := (coneCoverAt_iff_of_deletions fresh steps (depth + 2) 2).mpr cover
  rw [original] at transfer
  exact ⟨depth, transfer⟩

private theorem exists_maximal_face_above (F : Face J) : ∃ G : Face J, F ≤ G ∧ IsMax G := by
  obtain ⟨G, hFG, hG⟩ := Finite.exists_le_maximal (p := fun _ : Face J => True)
    (a := F) trivial
  exact ⟨G, hFG, fun _ h => hG.2 trivial h⟩

private theorem base_rigid (fresh : Fresh o J)
    (undominated : ∀ (a : Vertex J) (w : V),
      (∀ F ∈ J, a.val ∈ F → insert w F ∈ J) → w = a.val)
    (nonisolated : ∀ a : Vertex J, ∃ F : Face J,
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val) :
    MaximalFaceCriterion (relativeDerived (cone o J) J) (retainedBase (cone o J) J) := by
  have intersection (a : Vertex J) (w : V)
      (hw : ∀ F : Face J, IsMax F → a.val ∈ F.val → w ∈ F.val) : w = a.val := by
    apply undominated a w
    intro F hF ha
    obtain ⟨G, hFG, hG⟩ := exists_maximal_face_above (⟨F, hF⟩ : Face J)
    exact (J.isRelLowerSet_faces G.property).2
      (Finset.insert_subset (hw G hG (hFG ha)) hFG) (Finset.insert_nonempty _ _)
  apply relative_cone_maximal_face_criterion o fresh intersection
  intro a
  obtain ⟨F, ha, w, hw, hwa⟩ := nonisolated a
  obtain ⟨G, hFG, hG⟩ := exists_maximal_face_above F
  have haG := hFG ha
  by_contra hn
  apply hwa
  apply intersection a w
  intro H hH haH
  have eq : H = G := by
    by_contra hne
    exact hn ⟨H, G, hH, hG, hne, haH, haG⟩
  exact eq.symm ▸ hFG hw

private def retainedVertexOf (o : V) (a : Vertex J) : Vertex (retainedBase (cone o J) J) :=
  ⟨Sum.inl a.val, by
    apply mem_retainedBase_iff.mpr
    constructor
    · have hleft : ({Sum.inl a.val} :
          Finset (V ⊕ RelativeDerivedContiguity.OutsideFace (cone o J) J)).toLeft =
          {a.val} := by
        ext v
        simp [Finset.mem_toLeft]
      rw [hleft]
      exact a.property
    · ext lab
      simp [Finset.mem_toRight]⟩

/-- A base with no dominated or isolated vertices forces two pieces at every
ordinary subdivision depth of its original relative cone. -/
theorem cover_lower_of_nontrivial_undominated_base (fresh : Fresh o J)
    (undominated : ∀ (a : Vertex J) (w : V),
      (∀ F ∈ J, a.val ∈ F → insert w F ∈ J) → w = a.val)
    (nonisolated : ∀ a : Vertex J, ∃ F : Face J,
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val)
    (a : Vertex J) (depth k : ℕ) (cover : ConeCoverAt o J depth k) : 2 ≤ k := by
  obtain ⟨F, _, w, hw, hwa⟩ := nonisolated a
  let b : Vertex J :=
    ⟨w, (J.isRelLowerSet_faces F.property).2 (Finset.singleton_subset_iff.mpr hw)
      (Finset.singleton_nonempty _)⟩
  have hne : retainedVertexOf o b ≠ retainedVertexOf o a := by
    intro h
    exact hwa (Sum.inl.inj (congrArg Subtype.val h))
  exact cover_lower_of_rigid_subcomplex (retainedBase_le (cone o J) J)
    (base_rigid fresh undominated nonisolated) hne depth k cover

/-- A nontrivial undominated base of dimension at most two certifies stable
category exactly two of the original cone after any dominated deletions
ending in that base. -/
theorem stable_category_two_of_deletions_to_undominated_base {S T : Finset V}
    {dec : DecidableEq V} (fresh : Fresh o J) (supported : ∀ F ∈ J, F ⊆ S)
    (steps : ReflTransGen (@Delete V dec J) S T)
    (bound : ∀ F ∈ J, F ⊆ T → (F : Finset V).card ≤ 3)
    (undominated : ∀ (a : Vertex (baseOn J T)) (w : V),
      (∀ F ∈ baseOn J T, a.val ∈ F → insert w F ∈ baseOn J T) → w = a.val)
    (nonisolated : ∀ a : Vertex (baseOn J T), ∃ F : Face (baseOn J T),
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val) (a : Vertex (baseOn J T)) :
    IsLeast {k : ℕ | ∃ depth, ConeCoverAt o J depth k} 2 := by
  obtain ⟨depth, cover⟩ := two_cover_of_deletions_to_dimension_two fresh supported steps bound
  refine ⟨⟨depth + 2, cover⟩, ?_⟩
  rintro k ⟨r, c⟩
  have original : baseOn J S = J := by
    apply le_antisymm
    · intro F hF
      exact hF.1
    · intro F hF
      exact ⟨hF, supported F hF⟩
  rw [← original] at c
  have sameDec : dec = Classical.decEq V := Subsingleton.elim _ _
  subst dec
  exact cover_lower_of_nontrivial_undominated_base (J := baseOn J T)
    (fun F hF => fresh F hF.1) undominated nonisolated a r k
    ((coneCoverAt_iff_of_deletions fresh steps r k).mp c)

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase
