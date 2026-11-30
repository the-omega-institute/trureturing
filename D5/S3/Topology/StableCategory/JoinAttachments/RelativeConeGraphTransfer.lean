/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A categorical old colour and a graph factor give a stable relative cone two-cover. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover

/-! An ambient contraction of old colour 1 and a contiguity into the
one-skeleton on old colour 0 give a stable two-cover of the relative cone. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGraphTransfer

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (Fresh cone augmented_downward)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open RelativeDerivedContiguity
open RelativeDerivedConeColours (ImagesContiguous extendColour)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open OrdinaryCollarRetraction (colourComplex)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open RootedColourCover (colourFaces)
open MarkedNerveGraphAbsorption (hasCategoricalCover_of_height_two_factors)
open Relation (EqvGen ReflTransGen)

open private blue_categorical old_face from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
open private faceInclusion faceColour cutRed cutBlue fence_of_colour_chain graph_height from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover
open private mem_retainedBase_iff from D5.S3.Topology.RelativeDerivedContiguity
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization
  (contractibleSpace_relativeCone)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private transportContractibility from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

private abbrev Labels (J : PreAbstractSimplicialComplex V) (o : V) :=
  OutsideFace (cone o J) J

private abbrev Vertices (J : PreAbstractSimplicialComplex V) (o : V) := V ⊕ Labels J o

private abbrev K (J : PreAbstractSimplicialComplex V) (o : V) :=
  relativeDerived (cone o J) J

private def zeroSupport (label : V → Fin 2) (p : Labels J o) : Finset V :=
  (p.val.erase o).filter (fun v => label v = 0)

/-- The Boolean value `true` denotes colour 0. An exterior label has colour 0
when its carrier contains a retained vertex of colour 0. -/
def transferColour (label : V → Fin 2) : Vertices J o → Bool :=
  Sum.elim (fun v => decide (label v = 0)) (fun p => decide (zeroSupport label p).Nonempty)

private def zeroAnchor (label : V → Fin 2) (p : Labels J o) : V :=
  if h : (zeroSupport label p).Nonempty then Classical.choose h else o

private theorem zeroAnchor_mem (label : V → Fin 2) (p : Labels J o)
    (hp : (zeroSupport label p).Nonempty) :
    zeroAnchor label p ∈ (p.val.erase o) ∧ label (zeroAnchor label p) = 0 := by
  have hmem : zeroAnchor label p ∈ zeroSupport label p := by
    unfold zeroAnchor
    rw [dite_eq_left hp]
    exact Classical.choose_spec hp
  exact Finset.mem_filter.mp hmem

private abbrev ZeroRegion (J : PreAbstractSimplicialComplex V) (o : V) (label : V → Fin 2) :=
  colourComplex (K J o) (transferColour label)

private abbrev OldZero (J : PreAbstractSimplicialComplex V) (label : V → Fin 2) :=
  colourComplex J (fun v => decide (label v = 0))

private def place (label : V → Fin 2) : Vertices J o → V :=
  Sum.elim id (zeroAnchor label)

private def migrateRow (label : V → Fin 2) (n : ℕ) : Vertices J o → Vertices J o :=
  Sum.elim Sum.inl
    (fun p => if p.val.card ≤ n then Sum.inl (zeroAnchor label p) else Sum.inr p)

private theorem source_support (label : V → Fin 2) {s : Finset (Vertices J o)}
    (hs : s ∈ ZeroRegion J o label) {p : Labels J o} (hp : p ∈ s.toRight) :
    (zeroSupport label p).Nonempty :=
  of_decide_eq_true (hs.2 (.inr p) (Finset.mem_toRight.mp hp))

private theorem carrier_le_of_card_le {s : Finset (Labels J o)}
    (chain : IsChain (· ≤ ·) (s : Set (Labels J o)))
    {p q : Labels J o} (hp : p ∈ s) (hq : q ∈ s) (hcard : p.val.card ≤ q.val.card) :
    p ≤ q := by
  by_cases h : p = q
  · exact h.le
  rcases chain hp hq h with hpq | hqp
  · exact hpq
  · have he : q.val = p.val := Finset.eq_of_subset_of_card_le hqp hcard
    exact (Subtype.ext he.symm : p = q).le

private theorem row_step (fresh : Fresh o J) (label : V → Fin 2) (n : ℕ) :
    ImagesContiguous (ZeroRegion J o label) (K J o)
      (migrateRow label n) (migrateRow label (n + 1)) := by
  intro s hs
  have hm : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) :=
    hs.1
  let t := s.image (migrateRow label n) ∪ s.image (migrateRow label (n + 1))
  have old_origin (k : ℕ) {v : V} (hv : Sum.inl v ∈ s.image (migrateRow label k)) :
      v ∈ s.toLeft ∨ ∃ p ∈ s.toRight, p.val.card ≤ k ∧ zeroAnchor label p = v := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hv
    cases x with
    | inl w =>
      change (Sum.inl w : Vertices J o) = Sum.inl v at he
      have hw : w = v := Sum.inl.inj he
      subst v
      exact Or.inl (Finset.mem_toLeft.mpr hx)
    | inr p =>
      change (if p.val.card ≤ k then Sum.inl (zeroAnchor label p) else Sum.inr p) =
        Sum.inl v at he
      by_cases hp : p.val.card ≤ k
      · rw [ite_eq_left hp] at he
        exact Or.inr ⟨p, Finset.mem_toRight.mpr hx, hp, Sum.inl.inj he⟩
      · rw [ite_eq_right hp] at he
        cases he
  have right_origin (k : ℕ) {q : Labels J o}
      (hq : Sum.inr q ∈ s.image (migrateRow label k)) :
      q ∈ s.toRight ∧ k < q.val.card := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hq
    cases x with
    | inl v =>
      change (Sum.inl v : Vertices J o) = Sum.inr q at he
      cases he
    | inr p =>
      change (if p.val.card ≤ k then Sum.inl (zeroAnchor label p) else Sum.inr p) =
        Sum.inr q at he
      by_cases hp : p.val.card ≤ k
      · rw [ite_eq_left hp] at he
        cases he
      · rw [ite_eq_right hp] at he
        have hpq : p = q := Sum.inr.inj he
        subst q
        exact ⟨Finset.mem_toRight.mpr hx, Nat.lt_of_not_ge hp⟩
  have old_cases {v : V} (hv : v ∈ t.toLeft) :
      v ∈ s.toLeft ∨ ∃ p ∈ s.toRight, p.val.card ≤ n + 1 ∧ zeroAnchor label p = v := by
    rcases Finset.mem_union.mp (Finset.mem_toLeft.mp hv) with hv | hv
    · rcases old_origin n hv with hv | ⟨p, hp, hc, he⟩
      · exact Or.inl hv
      · exact Or.inr ⟨p, hp, hc.trans (Nat.le_succ n), he⟩
    · exact old_origin (n + 1) hv
  -- The union still contains the row-n copy of each label of size n + 1.
  have right_cases {q : Labels J o} (hq : q ∈ t.toRight) :
      q ∈ s.toRight ∧ n < q.val.card := by
    rcases Finset.mem_union.mp (Finset.mem_toRight.mp hq) with hq | hq
    · exact right_origin n hq
    · obtain ⟨hq', hc⟩ := right_origin (n + 1) hq
      exact ⟨hq', lt_of_le_of_lt (Nat.le_succ n) hc⟩
  change t.Nonempty ∧ mixedSimplex J Subtype.val t.toLeft (t.toRight : Set (Labels J o))
  refine ⟨(hm.1.image _).mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro hne
    by_cases hflag : s.toRight.Nonempty
    · obtain ⟨q, hq, hmax⟩ :=
        Finset.exists_max_image s.toRight (fun p => p.val.card) hflag
      have hsub : t.toLeft ⊆ q.val.erase o := by
        intro v hv
        rcases old_cases hv with hv | ⟨p, hp, _, rfl⟩
        · have hvo : v ≠ o := fun he => fresh _ (hm.2.1 ⟨v, hv⟩) (he ▸ hv)
          exact Finset.mem_erase.mpr ⟨hvo, hm.2.2.2 q hq hv⟩
        · have hpq : p.val ⊆ q.val := carrier_le_of_card_le hm.2.2.1 hp hq (hmax p hp)
          exact Finset.erase_subset_erase o hpq (zeroAnchor_mem label p
            (source_support label hs hp)).1
      exact (augmented_downward q.property.1.2 hsub).resolve_left hne.ne_empty
    · have hsub : t.toLeft ⊆ s.toLeft := by
        intro v hv
        rcases old_cases hv with hv | ⟨p, hp, _, _⟩
        · exact hv
        · exact (hflag ⟨p, hp⟩).elim
      exact (J.isRelLowerSet_faces (hm.2.1 (hne.mono hsub))).2 hsub hne
  · exact hm.2.2.1.mono (fun _ hq => (right_cases hq).1)
  · intro q hq v hv
    obtain ⟨hq', hc⟩ := right_cases hq
    rcases old_cases hv with hv | ⟨p, hp, hpCard, rfl⟩
    · exact hm.2.2.2 q hq' hv
    · have hpq : p.val ⊆ q.val := carrier_le_of_card_le hm.2.2.1 hp hq'
        (hpCard.trans (Nat.succ_le_of_lt hc))
      exact hpq (Finset.mem_of_mem_erase (zeroAnchor_mem label p
        (source_support label hs hp)).1)

private theorem row_zero (label : V → Fin 2) :
    migrateRow (J := J) (o := o) label 0 = id := by
  funext x
  cases x with
  | inl v => rfl
  | inr p =>
    have hp : ¬ p.val.card ≤ 0 := Nat.not_le_of_lt (Finset.card_pos.mpr p.property.1.1)
    change (if p.val.card ≤ 0 then Sum.inl (zeroAnchor label p) else Sum.inr p) = Sum.inr p
    exact ite_eq_right hp

private theorem row_last (label : V → Fin 2) :
    migrateRow (J := J) (o := o) label (Fintype.card V) = Sum.inl ∘ place label := by
  funext x
  cases x with
  | inl v => rfl
  | inr p =>
    have hp : p.val.card ≤ Fintype.card V := Finset.card_le_univ _
    change (if p.val.card ≤ Fintype.card V then Sum.inl (zeroAnchor label p) else Sum.inr p) =
      Sum.inl (zeroAnchor label p)
    exact ite_eq_left hp

private theorem migrate_chain (fresh : Fresh o J) (label : V → Fin 2) :
    ReflTransGen (ImagesContiguous (ZeroRegion J o label) (K J o))
      id (Sum.inl ∘ place label) := by
  have reach (n : ℕ) : ReflTransGen (ImagesContiguous (ZeroRegion J o label) (K J o))
      (migrateRow label 0) (migrateRow label n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (row_step fresh label n)
  simpa only [row_zero, row_last] using reach (Fintype.card V)

private theorem migrated_face (fresh : Fresh o J) (label : V → Fin 2)
    {s : Finset (Vertices J o)} (hs : s ∈ ZeroRegion J o label) :
    s.image (place label) ∈ OldZero J label := by
  let t := s.image (place label)
  have ht : t.Nonempty := ((K J o).isRelLowerSet_faces hs.1).1.image _
  have hrow := row_step fresh label (Fintype.card V) s hs
  have himage : s.image (Sum.inl ∘ place label) =
      t.image (Sum.inl : V → Vertices J o) := by
    rw [Finset.image_image]
  have hlast : s.image (migrateRow label (Fintype.card V)) ∈ K J o :=
    ((K J o).isRelLowerSet_faces hrow).2 Finset.subset_union_left
    (((K J o).isRelLowerSet_faces hs.1).1.image (migrateRow label (Fintype.card V)))
  rw [row_last, himage] at hlast
  have hleft : (t.image (Sum.inl : V → Vertices J o)).toLeft = t := by
    ext v
    simp [Finset.mem_toLeft]
  have htLeft : (t.image (Sum.inl : V → Vertices J o)).toLeft.Nonempty := by
    simpa only [hleft] using ht
  have hface := hlast.2.1 htLeft
  rw [hleft] at hface
  refine ⟨hface, ?_⟩
  intro v hv
  obtain ⟨(w | p), hw, rfl⟩ := Finset.mem_image.mp hv
  · exact hs.2 (.inl w) hw
  · exact decide_eq_true (zeroAnchor_mem label p
      (source_support label hs (Finset.mem_toRight.mpr hw))).2

private def liftOld (label : V → Fin 2) (g : V → V) : Vertices J o → Vertices J o :=
  Sum.inl ∘ g ∘ place label

private theorem liftOld_image (label : V → Fin 2) (g : V → V) (s : Finset (Vertices J o)) :
    s.image (liftOld label g) =
      ((s.image (place label)).image g).image Sum.inl := by
  simp only [liftOld, Finset.image_image, Function.comp_def]

private theorem transfer_chain (fresh : Fresh o J) (label : V → Fin 2) {f : V → V}
    (contract : ReflTransGen (ImagesContiguous (OldZero J label) J) id f) :
    ReflTransGen (ImagesContiguous (ZeroRegion J o label) (K J o)) id (liftOld label f) := by
  have lift_step (u v : V → V) (h : ImagesContiguous (OldZero J label) J u v) :
      ImagesContiguous (ZeroRegion J o label) (K J o) (liftOld label u) (liftOld label v) := by
    intro s hs
    rw [liftOld_image, liftOld_image, ← Finset.image_union]
    exact old_face (h _ (migrated_face fresh label hs))
  have lifted := ReflTransGen.lift
    (r := ImagesContiguous (OldZero J label) J)
    (p := ImagesContiguous (ZeroRegion J o label) (K J o))
    (liftOld label) lift_step _ _ contract
  exact (migrate_chain fresh label).trans lifted

/-- The retained 1-skeleton, embedded into the relative cone. -/
private def retainedGraph (J : PreAbstractSimplicialComplex V) (o : V) :
    PreAbstractSimplicialComplex (Vertices J o) where
  faces := {s | s ∈ retainedBase (cone o J) J ∧ s.card ≤ 2}
  isRelLowerSet_faces := by
    intro s hs
    have h := (retainedBase (cone o J) J).isRelLowerSet_faces hs.1
    exact ⟨h.1, fun _ hsub hne => ⟨h.2 hsub hne, (Finset.card_le_card hsub).trans hs.2⟩⟩

private theorem transfer_endpoint (fresh : Fresh o J) (label : V → Fin 2) {f : V → V}
    (contract : ReflTransGen (ImagesContiguous (OldZero J label) J) id f)
    (graph_card : ∀ s ∈ OldZero J label, (s.image f).card ≤ 2) :
    ∀ s ∈ ZeroRegion J o label, s.image (liftOld label f) ∈ retainedGraph J o := by
  intro s hs
  let t := s.image (place label)
  have ht : t ∈ OldZero J label := migrated_face fresh label hs
  have hface : t.image f ∈ J := by
    rcases contract.cases_tail with he | ⟨g, _, hgf⟩
    · simpa only [he, Finset.image_id] using ht.1
    · exact (J.isRelLowerSet_faces (hgf t ht)).2 Finset.subset_union_right
        (((OldZero J label).isRelLowerSet_faces ht).1.image f)
  rw [liftOld_image]
  refine ⟨?_, Finset.card_image_le.trans (graph_card t ht)⟩
  apply mem_retainedBase_iff.mpr
  refine ⟨?_, ?_⟩
  · have hleft :
        (((s.image (place label)).image f).image (Sum.inl : V → Vertices J o)).toLeft =
          (s.image (place label)).image f := by
      ext v
      simp [Finset.mem_toLeft]
    rw [hleft]
    exact hface
  · ext r
    simp [Finset.mem_toRight]

private theorem blue_factor (fresh : Fresh o J) (label : V → Fin 2) (a : V)
    (ha : ({a} : Finset V) ∈ J)
    (contract : ReflTransGen
      (ImagesContiguous (colourComplex J (fun v => decide (label v = 1))) J) id (fun _ => a)) :
    let c := transferColour (J := J) (o := o) label
    let R : Set (Face (K J o)) := {x | (!faceColour c x) = true}
    ∃ tip : Face (K J o), EqvGen (· ≤ ·) (OrderEmbedding.subtype R).toOrderHom
      (OrderHom.const R tip) := by
  dsimp only
  let c := transferColour (J := J) (o := o) label
  let R : Set (Face (K J o)) := {x | (!faceColour c x) = true}
  let B := colourFaces (K J o) (K J o) (extendColour label) 1
  let project : R →o B :=
    ⟨fun x => ⟨x.val, ⟨x.val.property, fun z hz => by
      have hc := (cutBlue c x).property.2 z hz
      cases z with
      | inl v =>
        change (!decide (label v = 0)) = true at hc
        change decide (label v = 1) = true
        have possibilities : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
          intro i
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases possibilities (label v) with h | h
        · simp [h] at hc
        · exact decide_eq_true h
      | inr p =>
        change decide ((1 : Fin 2) = 1) = true
        exact decide_eq_true rfl⟩⟩, fun _ _ h => h⟩
  have ambient : Categorical B := blue_categorical J o fresh label a ha contract
  obtain ⟨tip, fence⟩ := ambient
  have hmap := map_fence (fun m : B →o Face (K J o) => m.comp project)
    (fun _ _ h => .rel _ _ (fun x => (OrderHom.le_def.mp h) (project x))) fence
  have hstart :
      (OrderEmbedding.subtype R).toOrderHom =
        (OrderEmbedding.subtype B).toOrderHom.comp project := by
    apply OrderHom.ext
    funext x
    rfl
  refine ⟨tip, ?_⟩
  rw [hstart]
  exact hmap

/-- A categorical old colour and an old colour that fences into the retained
one-skeleton give a stable categorical lower cover with two indexed pieces. -/
theorem two_cover_of_relative_cone_graph_transfer
    (J : PreAbstractSimplicialComplex V) (o : V) (fresh : Fresh o J)
    (label : V → Fin 2) (a₁ : V) (ha₁ : ({a₁} : Finset V) ∈ J)
    (contract₁ : ReflTransGen
      (ImagesContiguous (colourComplex J (fun v => decide (label v = 1))) J) id
        (fun _ => a₁))
    (f : V → V)
    (contract₀ : ReflTransGen (ImagesContiguous (colourComplex J (fun v => decide (label v = 0))) J)
      id f)
    (graph_card : ∀ s ∈ colourComplex J (fun v => decide (label v = 0)), (s.image f).card ≤ 2) :
    let P := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
      (finiteSpaceSubdivision P (depth + 2)).2 2 := by
  dsimp only
  let c := transferColour (J := J) (o := o) label
  let G := retainedGraph J o
  let gle : G ≤ K J o := fun _ hs => retainedBase_le (cone o J) J hs.1
  obtain ⟨redPre, redFence⟩ := fence_of_colour_chain (cutRed c)
    (fun _ => Finset.filter_subset _ _) (fun _ h => h.1) gle (liftOld label f)
    (transfer_chain fresh label contract₀) (transfer_endpoint fresh label contract₀ graph_card)
  obtain ⟨tip, blueFence⟩ := blue_factor fresh label a₁ ha₁ contract₁
  let : ContractibleSpace (Space (K J o)) :=
    transportContractibility _ _ _
      (contractibleSpace_relativeCone o J)
  exact hasCategoricalCover_of_height_two_factors (K J o) (faceColour c)
    redPre (faceInclusion gle) (OrderHom.const _ (0 : Fin 1)) (OrderHom.const (Fin 1) tip)
    redFence blueFence (fun _ _ _ => graph_height (G := G) (fun _ hs => hs.2))
    (by
      intro u v _ huv _
      exact (ne_of_lt huv) (Subsingleton.elim u v))

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGraphTransfer
