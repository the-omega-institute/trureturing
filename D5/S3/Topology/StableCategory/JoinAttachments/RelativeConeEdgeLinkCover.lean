/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conical edge links give a stable two-cover of the relative derived cone. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
import D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

/-! A two-colour graph factorization for the relative derived cone, using
one ambient red link anchor per blue edge. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh cone augmented_downward)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open RelativeDerivedContiguity
open BarycentricGraphDistance (Face)
open BarycentricBaseRigidity (faceImage)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift (ofTotal of_total_simplicial)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open MarkedNerveGraphAbsorption (hasCategoricalCover_of_height_two_factors)
open RelativeDerivedConeColours (ImagesContiguous)
open Relation (EqvGen ReflTransGen)

open private exterior exterior_contains_apex mixed_step vertex_chain from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
open private faceMap ofTotal_faceImage simplicial_left from
  D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private transportContractibility from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

private abbrev Labels (J : PreAbstractSimplicialComplex V) (o : V) :=
  OutsideFace (cone o J) J

private abbrev Vertices (J : PreAbstractSimplicialComplex V) (o : V) :=
  V ⊕ Labels J o

private abbrev K (J : PreAbstractSimplicialComplex V) (o : V) :=
  relativeDerived (cone o J) J

private def blue (red : V → Bool) (v : V) : Bool := !red v

/-- Each blue edge has an anchor coning its entire ambient red link,
including the empty red support. -/
def AnchoredRedLinks (J : PreAbstractSimplicialComplex V) (red : V → Bool) : Prop :=
  ∀ b ∈ colourComplex J (blue red), b.card = 2 →
    ∃ a, red a = true ∧
      ∀ s : Finset V, (∀ x ∈ s, red x = true) →
        b ∪ s ∈ J → b ∪ insert a s ∈ J

private def blueSupport (red : V → Bool) (p : Labels J o) : Finset V :=
  (p.val.erase o).filter (fun v => blue red v = true)

/-- An exterior vertex belongs to the red colour exactly when its blue
support is an edge. -/
def splitColour (J : PreAbstractSimplicialComplex V) (o : V) (red : V → Bool) :
    Vertices J o → Bool :=
  Sum.elim red (fun p => decide ((blueSupport red p).card = 2))

private theorem blueSupport_mono (red : V → Bool) :
    Monotone (blueSupport (J := J) (o := o) red) :=
  fun _ _ h => Finset.filter_subset_filter _ (Finset.erase_subset_erase o h)

private theorem blueSupport_face (red : V → Bool) (p : Labels J o) :
    AugmentedFace J (blueSupport red p) :=
  augmented_downward p.property.1.2 (Finset.filter_subset _ _)

private theorem blueSupport_mem (red : V → Bool) (p : Labels J o)
    (hne : (blueSupport red p).Nonempty) :
    blueSupport red p ∈ colourComplex J (blue red) :=
  ⟨(blueSupport_face red p).resolve_left hne.ne_empty,
    fun _ hv => (Finset.mem_filter.mp hv).2⟩

private theorem blueSupport_card (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) (p : Labels J o) :
    (blueSupport red p).card ≤ 2 := by
  by_cases h : (blueSupport red p).Nonempty
  · exact hB _ (blueSupport_mem red p h)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    decide

private def edgeAnchor (red : V → Bool) (link : AnchoredRedLinks J red)
    (b : Finset V) : V := by
  classical
  exact if h : b ∈ colourComplex J (blue red) ∧ b.card = 2 then
    Classical.choose (link b h.1 h.2)
  else o

private theorem edgeAnchor_spec (red : V → Bool) (link : AnchoredRedLinks J red)
    (b : Finset V) (hb : b ∈ colourComplex J (blue red)) (hc : b.card = 2) :
    red (edgeAnchor (o := o) red link b) = true ∧
      ∀ s : Finset V, (∀ x ∈ s, red x = true) →
        b ∪ s ∈ J → b ∪ insert (edgeAnchor (o := o) red link b) s ∈ J := by
  unfold edgeAnchor
  rw [dite_eq_left ⟨hb, hc⟩]
  exact Classical.choose_spec (link b hb hc)

private theorem edgeAnchor_label (red : V → Bool) (link : AnchoredRedLinks J red)
    (p : Labels J o) (hp : (blueSupport red p).card = 2) :
    red (edgeAnchor (o := o) red link (blueSupport red p)) = true :=
  (edgeAnchor_spec red link _ (blueSupport_mem red p (Finset.card_pos.mp (hp.symm ▸ Nat.zero_lt_succ 1))) hp).1

private theorem enlarged_support_face (red : V → Bool) (link : AnchoredRedLinks J red)
    (p : Labels J o) (hp : (blueSupport red p).card = 2) :
    AugmentedFace J (insert (edgeAnchor (o := o) red link (blueSupport red p))
      (p.val.erase o)) := by
  let b := blueSupport red p
  let s := (p.val.erase o).filter (fun v => red v = true)
  let a := edgeAnchor (o := o) red link b
  have hb : b ∈ colourComplex J (blue red) :=
    blueSupport_mem red p (Finset.card_pos.mp (hp.symm ▸ Nat.zero_lt_succ 1))
  have hs (x : V) (hx : x ∈ s) : red x = true := (Finset.mem_filter.mp hx).2
  have hsplit : b ∪ s = p.val.erase o := by
    ext v
    cases hv : red v <;> simp [b, s, blueSupport, blue, hv]
  have hsupp : p.val.erase o ∈ J := by
    rcases p.property.1.2 with he | hj
    · have hsub : b ⊆ p.val.erase o := Finset.filter_subset _ _
      rw [he] at hsub
      have he' := Finset.subset_empty.mp hsub
      change b.card = 2 at hp
      simp [he'] at hp
    · exact hj
  have hface : b ∪ insert a s ∈ J :=
    (edgeAnchor_spec red link b hb hp).2 s hs (hsplit.symm ▸ hsupp)
  have heq : b ∪ insert a s = insert a (p.val.erase o) := by
    rw [← hsplit]
    ext v
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  exact Or.inr (heq ▸ hface)

private def enlarge (fresh : Fresh o J) (red : V → Bool) (link : AnchoredRedLinks J red)
    (p : Labels J o) : Labels J o :=
  if hp : (blueSupport red p).card = 2 then
    exterior fresh _ (enlarged_support_face red link p hp)
  else p

private theorem enlarge_val (fresh : Fresh o J) (red : V → Bool)
    (link : AnchoredRedLinks J red) (p : Labels J o) (hp : (blueSupport red p).card = 2) :
    (enlarge fresh red link p).val =
      insert (edgeAnchor (o := o) red link (blueSupport red p)) p.val := by
  rw [enlarge, dite_eq_left hp]
  change insert o (insert _ (p.val.erase o)) = _
  rw [Finset.insert_comm, Finset.insert_erase (exterior_contains_apex p)]

private theorem le_enlarge (fresh : Fresh o J) (red : V → Bool) (link : AnchoredRedLinks J red)
    (p : Labels J o) : p ≤ enlarge fresh red link p := by
  by_cases hp : (blueSupport red p).card = 2
  · change p.val ⊆ (enlarge fresh red link p).val
    rw [enlarge_val fresh red link p hp]
    exact Finset.subset_insert _ _
  · simp only [enlarge, dite_eq_right hp, le_refl]

private theorem same_blue_edge (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) {p q : Labels J o}
    (hpq : p ≤ q) (hp : (blueSupport red p).card = 2) :
    blueSupport red p = blueSupport red q :=
  Finset.eq_of_subset_of_card_le (blueSupport_mono red hpq)
    (by rw [hp]; exact blueSupport_card red hB q)

private def enlargeLabels (fresh : Fresh o J) (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) (link : AnchoredRedLinks J red) :
    Labels J o →o Labels J o where
  toFun := enlarge fresh red link
  monotone' := by
    intro p q hpq
    by_cases hp : (blueSupport red p).card = 2
    · have same := same_blue_edge red hB hpq hp
      have hq : (blueSupport red q).card = 2 := same ▸ hp
      change (enlarge fresh red link p).val ⊆ (enlarge fresh red link q).val
      rw [enlarge_val fresh red link p hp, enlarge_val fresh red link q hq, same]
      exact Finset.insert_subset_insert _ hpq
    · change enlarge fresh red link p ≤ enlarge fresh red link q
      rw [enlarge, dite_eq_right hp]
      exact hpq.trans (le_enlarge fresh red link q)

private def projectLabels (fresh : Fresh o J) (red : V → Bool) :
    Labels J o →o Labels J o :=
  ⟨fun p => exterior fresh (blueSupport red p) (blueSupport_face red p),
    fun _ _ h => Finset.insert_subset_insert o (blueSupport_mono red h)⟩

private theorem support_project (fresh : Fresh o J) (red : V → Bool) (p : Labels J o) :
    (projectLabels fresh red p).val.erase o = blueSupport red p := by
  change (insert o (blueSupport red p)).erase o = _
  exact Finset.erase_insert
    (fun h => Finset.notMem_erase o p.val ((Finset.mem_filter.mp h).1))

section Finite

-- Lift fixed-base comparisons on carrier rows to contiguity of vertex maps.
private theorem interpolate_rows {D : PreAbstractSimplicialComplex (Vertices J o)}
    {B : PreAbstractSimplicialComplex V}
    (source : ∀ s ∈ D, mixedSimplex B Subtype.val s.toLeft
      (s.toRight : Set (Labels J o)))
    (base_le : B ≤ J) (f g upper : Labels J o →o Labels J o)
    (hf : ∀ p, f p ≤ upper p) (hg : ∀ p, g p ≤ upper p)
    (hfi : ∀ old (flag : Set (Labels J o)), mixedSimplex B Subtype.val old flag →
      ∀ p ∈ flag, old ⊆ (f p).val)
    (hgi : ∀ old (flag : Set (Labels J o)), mixedSimplex B Subtype.val old flag →
      ∀ p ∈ flag, old ⊆ (g p).val) :
    ReflTransGen (ImagesContiguous D (K J o)) (Sum.map id f) (Sum.map id g) := by
  let rank (p : Labels J o) := p.val.card
  have hrank : StrictMono rank := fun _ _ h => Finset.card_lt_card h
  have hbound (p : Labels J o) : rank p ≤ Fintype.card V := Finset.card_le_univ _
  have hbase (s : Finset V) (hs : s ∈ B) : s.image id ∈ J := by
    rw [Finset.image_id]
    exact base_le hs
  have hinside (F : Labels J o →o Labels J o)
      (h : ∀ old (flag : Set (Labels J o)), mixedSimplex B Subtype.val old flag →
        ∀ p ∈ flag, old ⊆ (F p).val)
      (old : Finset V) (flag : Set (Labels J o))
      (hm : mixedSimplex B Subtype.val old flag) (p : Labels J o) (hp : p ∈ flag) :
      old.image id ⊆ (F p).val := by
    rw [Finset.image_id]
    exact h old flag hm p hp
  let R (u v : (V → V) × (Labels J o →o Labels J o)) :=
    mixedContiguous B Subtype.val J Subtype.val u.1 v.1 u.2 v.2
  have rows : ReflTransGen R (id, f) (id, g) :=
    interpolateMixedMaps B Subtype.val J Subtype.val (fun _ _ h => h)
      rank hrank (Fintype.card V) hbound id id f g upper hf hg hbase hbase
      (fun s hs => by simpa only [Finset.union_self] using hbase s hs)
      (hinside f hfi) (hinside g hgi)
  exact ReflTransGen.lift (r := R) (p := ImagesContiguous D (K J o))
    (fun u => Sum.map u.1 u.2) (fun _ _ h => mixed_step source h) _ _ rows

private theorem sum_map_id : (Sum.map id (OrderHom.id : Labels J o →o Labels J o) :
    Vertices J o → Vertices J o) = id := by
  funext x
  cases x <;> rfl

private def redGraph (J : PreAbstractSimplicialComplex V) (o : V) (red : V → Bool) :=
  colourComplex (K J o) (Sum.elim red (fun _ => false))

-- The retained blue graph with the paths from each old vertex through its
-- singleton label to the empty label.
private def blueGraph (J : PreAbstractSimplicialComplex V) (o : V) (red : V → Bool) :=
  colourComplex (K J o) (Sum.elim (blue red) (fun p => decide
    (p.val.erase o = blueSupport (J := J) (o := o) red p ∧ (p.val.erase o).card ≤ 1)))

private theorem right_is_red (red : V → Bool) {s : Finset (Vertices J o)}
    (hs : s ∈ colourComplex (K J o) (splitColour J o red)) {p : Labels J o}
    (hp : p ∈ s.toRight) : (blueSupport red p).card = 2 :=
  of_decide_eq_true (hs.2 (.inr p) (Finset.mem_toRight.mp hp))

private def placeAnchor (red : V → Bool) (link : AnchoredRedLinks J red) :
    Vertices J o → Vertices J o :=
  fun v => Sum.inl (Sum.elim id (fun p => edgeAnchor (o := o) red link (blueSupport red p)) v)

private theorem collapse_to_anchors (fresh : Fresh o J) (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) (link : AnchoredRedLinks J red) :
    ImagesContiguous (colourComplex (K J o) (splitColour J o red)) (K J o)
      (Sum.map id (enlargeLabels fresh red hB link)) (placeAnchor (J := J) (o := o) red link) := by
  intro s hs
  let grow := enlargeLabels fresh red hB link
  have hm : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) :=
    hs.1
  by_cases hflag : s.toRight.Nonempty
  · obtain ⟨p, hp⟩ := hflag
    let a := edgeAnchor (o := o) red link (blueSupport red p)
    let old := insert a s.toLeft
    let flag := s.toRight.image grow
    have same (q : Labels J o) (hq : q ∈ s.toRight) :
        blueSupport red q = blueSupport red p := by
      by_cases h : q = p
      · rw [h]
      rcases hm.2.2.1 hq hp h with hqp | hpq
      · exact same_blue_edge red hB hqp (right_is_red red hs hq)
      · exact (same_blue_edge red hB hpq (right_is_red red hs hp)).symm
    have hcarrier (q : Labels J o) (hq : q ∈ s.toRight) :
        (grow q).val = insert a q.val := by
      change (enlarge fresh red link q).val = _
      rw [enlarge_val fresh red link q (right_is_red red hs hq), same q hq]
    have hold (q : Labels J o) (hq : q ∈ s.toRight) : old ⊆ (grow q).val := by
      rw [hcarrier q hq]
      exact Finset.insert_subset_insert _ (hm.2.2.2 q hq)
    have old_face : old ∈ J := by
      have hne : old.Nonempty := Finset.insert_nonempty _ _
      have haug : AugmentedFace J (insert a (p.val.erase o)) :=
        enlarged_support_face red link p (right_is_red red hs hp)
      have hlarge : insert a (p.val.erase o) ∈ J :=
        haug.resolve_left (Finset.insert_nonempty _ _).ne_empty
      refine (J.isRelLowerSet_faces hlarge).2 (Finset.insert_subset_insert _ ?_) hne
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => fresh _ (hm.2.1 ⟨x, hx⟩) (h ▸ hx),
        hm.2.2.2 p hp hx⟩
    have target : old.disjSum flag ∈ K J o := by
      change (old.disjSum flag).Nonempty ∧ mixedSimplex J Subtype.val
        (old.disjSum flag).toLeft ((old.disjSum flag).toRight : Set (Labels J o))
      rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
      refine ⟨⟨Sum.inl a, Finset.inl_mem_disjSum.mpr (Finset.mem_insert_self _ _)⟩,
        fun _ => old_face, ?_, ?_⟩
      · change IsChain (· ≤ ·) (↑(s.toRight.image grow) : Set (Labels J o))
        rw [Finset.coe_image]
        exact hm.2.2.1.image grow
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact hold r hr
    refine ((K J o).isRelLowerSet_faces target).2
      (Finset.union_subset ?_ ?_) ((hm.1.image _).mono Finset.subset_union_left)
    · intro v hv
      obtain ⟨(x | q), hx, rfl⟩ := Finset.mem_image.mp hv
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_insert_of_mem (Finset.mem_toLeft.mpr hx))
      · exact Finset.inr_mem_disjSum.mpr
          (Finset.mem_image_of_mem grow (Finset.mem_toRight.mpr hx))
    · intro v hv
      obtain ⟨(x | q), hx, rfl⟩ := Finset.mem_image.mp hv
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_insert_of_mem (Finset.mem_toLeft.mpr hx))
      · change Sum.inl (edgeAnchor (o := o) red link (blueSupport red q)) ∈ old.disjSum flag
        rw [same q (Finset.mem_toRight.mpr hx)]
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_insert_self _ _)
  · have fixed (f : Vertices J o → Vertices J o)
        (h : ∀ x : V, f (.inl x) = .inl x) : s.image f = s := by
      calc
        s.image f = s.image id := by
          apply Finset.image_congr
          rintro (x | p) hv
          · exact h x
          · exact (hflag ⟨p, Finset.mem_toRight.mpr hv⟩).elim
        _ = s := Finset.image_id
    rw [fixed (Sum.map id grow) (fun _ => rfl), fixed (placeAnchor (J := J) (o := o) red link) (fun _ => rfl),
      Finset.union_self]
    exact hs.1

private theorem red_chain (fresh : Fresh o J) (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) (link : AnchoredRedLinks J red) :
    let D := colourComplex (K J o) (splitColour J o red)
    ReflTransGen (ImagesContiguous D (K J o)) id (placeAnchor (J := J) (o := o) red link) ∧
      ∀ s ∈ D, s.image (placeAnchor (J := J) (o := o) red link) ∈ redGraph J o red := by
  dsimp only
  let grow := enlargeLabels fresh red hB link
  have step := collapse_to_anchors fresh red hB link
  have chain : ReflTransGen (ImagesContiguous
      (colourComplex (K J o) (splitColour J o red)) (K J o)) id (Sum.map id grow) := by
    rw [← sum_map_id (J := J) (o := o)]
    exact interpolate_rows (D := colourComplex (K J o) (splitColour J o red)) (B := J)
      (fun _ hs => hs.1.2) le_rfl OrderHom.id grow grow
      (le_enlarge fresh red link) (fun _ => le_rfl)
      (hfi := fun _ _ hm => hm.2.2)
      (hgi := fun _ _ hm p hp => (hm.2.2 p hp).trans (le_enlarge fresh red link p))
  refine ⟨chain.tail step, ?_⟩
  intro s hs
  refine ⟨((K J o).isRelLowerSet_faces (step s hs)).2 Finset.subset_union_right
    (((K J o).isRelLowerSet_faces hs.1).1.image _), ?_⟩
  intro v hv
  obtain ⟨(x | p), hx, rfl⟩ := Finset.mem_image.mp hv
  · exact hs.2 (.inl x) hx
  · exact edgeAnchor_label red link p (right_is_red red hs (Finset.mem_toRight.mpr hx))

private theorem blue_chain (fresh : Fresh o J) (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2) :
    let D := colourComplex (K J o) (fun v => !(splitColour J o red v))
    let project := Sum.map id (projectLabels fresh red)
    ReflTransGen (ImagesContiguous D (K J o)) id project ∧
      ∀ s ∈ D, s.image project ∈ blueGraph J o red := by
  dsimp only
  let D := colourComplex (K J o) (fun v => !(splitColour J o red v))
  let B := colourComplex J (blue red)
  let project := projectLabels fresh red
  have source (s : Finset (Vertices J o)) (hs : s ∈ D) :
      mixedSimplex B Subtype.val s.toLeft (s.toRight : Set (Labels J o)) := by
    have hm : mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) := hs.1.2
    refine ⟨fun hn => ⟨hm.1 hn, ?_⟩, hm.2⟩
    intro v hv
    exact hs.2 (.inl v) (Finset.mem_toLeft.mp hv)
  have shrinking (p : Labels J o) : project p ≤ p := by
    change insert o (blueSupport red p) ⊆ p.val
    exact Finset.insert_subset_iff.mpr ⟨exterior_contains_apex p,
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have inside (old : Finset V) (flag : Set (Labels J o))
      (hm : mixedSimplex B Subtype.val old flag) (p : Labels J o) (hp : p ∈ flag) :
      old ⊆ (project p).val := by
    change old ⊆ insert o (blueSupport red p)
    intro v hv
    have hOld := hm.1 ⟨v, hv⟩
    have hne : v ≠ o := fun h => fresh old hOld.1 (h ▸ hv)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, hm.2.2 p hp hv⟩, hOld.2 v hv⟩)
  have chain : ReflTransGen (ImagesContiguous D (K J o)) id (Sum.map id project) := by
    rw [← sum_map_id (J := J) (o := o)]
    exact interpolate_rows (B := B) source (fun _ hs => hs.1) OrderHom.id project OrderHom.id
      (fun _ => le_rfl) shrinking (fun _ _ hm => hm.2.2) inside
  have simpProject (s : Finset (Vertices J o)) (hs : s ∈ D) :
      s.image (Sum.map id project) ∈ K J o := by
    have hrefl : mixedContiguous B Subtype.val J Subtype.val id id project project := by
      intro old flag hm
      rw [Finset.union_self, Finset.image_id, Set.union_self]
      refine ⟨fun hn => (hm.1 hn).1, hm.2.1.image project, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact inside old flag hm p hp
    simpa only [Finset.union_self] using mixed_step source hrefl s hs
  refine ⟨chain, ?_⟩
  intro s hs
  refine ⟨simpProject s hs, ?_⟩
  intro v hv
  obtain ⟨(x | p), hx, rfl⟩ := Finset.mem_image.mp hv
  · exact hs.2 (.inl x) hx
  · have hnot : (blueSupport red p).card ≠ 2 := by
      intro he
      have hh := hs.2 (.inr p) hx
      change (!decide ((blueSupport red p).card = 2)) = true at hh
      simp [he] at hh
    have hbound := blueSupport_card red hB p
    change decide ((project p).val.erase o = blueSupport red (project p) ∧
      ((project p).val.erase o).card ≤ 1) = true
    apply decide_eq_true
    have he : (project p).val.erase o = blueSupport red p := support_project fresh red p
    refine ⟨?_, by rw [he]; exact Nat.le_of_lt_succ (lt_of_le_of_ne hbound hnot)⟩
    change (project p).val.erase o =
      ((project p).val.erase o).filter (fun v => blue red v = true)
    rw [he]
    ext v
    simp only [blueSupport, Finset.mem_filter, and_assoc, and_self]

private theorem redGraph_card (red : V → Bool)
    (hA : ∀ a ∈ colourComplex J red, a.card ≤ 2)
    (s : Finset (Vertices J o)) (hs : s ∈ redGraph J o red) : s.card ≤ 2 := by
  have hr : s.toRight = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact Bool.false_ne_true (hs.2 (.inr p) (Finset.mem_toRight.mp hp))
  have hsum := Finset.card_toLeft_add_card_toRight (u := s)
  rw [hr, Finset.card_empty, Nat.add_zero] at hsum
  have hn : s.toLeft.Nonempty := by
    obtain ⟨(v | p), hv⟩ := ((K J o).isRelLowerSet_faces hs.1).1
    · exact ⟨v, Finset.mem_toLeft.mpr hv⟩
    · have hp := Finset.mem_toRight.mpr hv
      rw [hr] at hp
      exact (Finset.notMem_empty _ hp).elim
  rw [← hsum]
  exact hA _ ⟨hs.1.2.1 hn, fun v hv => hs.2 (.inl v) (Finset.mem_toLeft.mp hv)⟩

private theorem blueGraph_card (fresh : Fresh o J) (red : V → Bool)
    (hB : ∀ b ∈ colourComplex J (blue red), b.card ≤ 2)
    (s : Finset (Vertices J o)) (hs : s ∈ blueGraph J o red) : s.card ≤ 2 := by
  have hm : mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) := hs.1.2
  let support (p : Labels J o) := p.val.erase o
  have hsupport (p : Labels J o) (hp : p ∈ s.toRight) :
      support p = blueSupport red p ∧ (support p).card ≤ 1 :=
    of_decide_eq_true (hs.2 (.inr p) (Finset.mem_toRight.mp hp))
  have comparable (p q : Labels J o) (hp : p ∈ s.toRight) (hq : q ∈ s.toRight) :
      support p ⊆ support q ∨ support q ⊆ support p := by
    by_cases he : p = q
    · exact Or.inl (he ▸ Finset.Subset.rfl)
    exact (hm.2.1 hp hq he).imp (Finset.erase_subset_erase o) (Finset.erase_subset_erase o)
  have inj (p q : Labels J o) (he : support p = support q) : p = q := by
    apply Subtype.ext
    have hp := Finset.insert_erase (exterior_contains_apex p)
    have hq := Finset.insert_erase (exterior_contains_apex q)
    exact hp.symm.trans ((congrArg (insert o) he).trans hq)
  have hsum := Finset.card_toLeft_add_card_toRight (u := s)
  by_cases hold : s.toLeft.Nonempty
  · by_cases hflag : s.toRight.Nonempty
    · have old_le_support (p : Labels J o) (hp : p ∈ s.toRight) :
          s.toLeft ⊆ support p := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun h => fresh _ (hm.1 hold) (h ▸ hx), hm.2.2 p hp hx⟩
      have old_eq (p : Labels J o) (hp : p ∈ s.toRight) : s.toLeft = support p :=
        Finset.eq_of_subset_of_card_le (old_le_support p hp)
          ((hsupport p hp).2.trans (Finset.card_pos.mpr hold))
      obtain ⟨p, hp⟩ := hflag
      have hl : s.toLeft.card ≤ 1 := by
        rw [old_eq p hp]
        exact (hsupport p hp).2
      have hr : s.toRight.card ≤ 1 := Finset.card_le_one.mpr
        (fun p hp q hq => inj p q ((old_eq p hp).symm.trans (old_eq q hq)))
      rw [← hsum]
      exact Nat.add_le_add hl hr
    · have hr := Finset.not_nonempty_iff_eq_empty.mp hflag
      have hl := hB s.toLeft ⟨hm.1 hold, fun x hx => hs.2 (.inl x) (Finset.mem_toLeft.mp hx)⟩
      rw [hr, Finset.card_empty, Nat.add_zero] at hsum
      exact hsum ▸ hl
  · have hr : s.toRight.card ≤ 2 := by
      have h := Finset.card_le_card_of_injOn (fun p : Labels J o => (support p).card)
        (t := ({0, 1} : Finset ℕ)) (s := s.toRight) (by
          intro p hp
          have hc := (hsupport p hp).2
          change (support p).card ∈ ({0, 1} : Finset ℕ)
          by_cases hz : (support p).card = 0
          · rw [hz]
            exact Finset.mem_insert_self _ _
          · have he := Nat.le_antisymm hc (Nat.pos_of_ne_zero hz)
            rw [he]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by
          intro p hp q hq he
          apply inj p q
          rcases comparable p q hp hq with hpq | hqp
          · exact Finset.eq_of_subset_of_card_le hpq (le_of_eq he.symm)
          · exact (Finset.eq_of_subset_of_card_le hqp (le_of_eq he)).symm)
      exact h.trans Finset.card_le_two
    rw [Finset.not_nonempty_iff_eq_empty.mp hold, Finset.card_empty, Nat.zero_add] at hsum
    exact hsum ▸ hr

private def faceInclusion {X : Type} {G L : PreAbstractSimplicialComplex X}
    (h : G ≤ L) : Face G →o Face L :=
  ⟨fun s => ⟨s.val, h s.property⟩, fun _ _ hst => hst⟩

private theorem fence_of_colour_chain {X : Type} {L D G : PreAbstractSimplicialComplex X}
    {R : Set (Face L)} (cut : R →o Face D) (below : ∀ x, (cut x).val ⊆ x.val.val)
    (dle : D ≤ L) (gle : G ≤ L) (f : X → X)
    (chain : ReflTransGen (ImagesContiguous D L) id f) (terminal : ∀ s ∈ D, s.image f ∈ G) :
    ∃ pre : R →o Face G, EqvGen (· ≤ ·)
      (OrderEmbedding.subtype R).toOrderHom ((faceInclusion gle).comp pre) := by
  let pre : R →o Face G :=
    ⟨fun x => ⟨(cut x).val.image f, terminal _ (cut x).property⟩,
      fun _ _ h => Finset.image_subset_image (cut.monotone h)⟩
  have hzero (s : Finset X) (hs : s ∈ D) : s.image id ∈ L := by
    rw [Finset.image_id]
    exact dle hs
  have hlast (s : Finset X) (hs : s ∈ D) : s.image f ∈ L := gle (terminal s hs)
  let M := faceMap (ofTotal id hzero) (of_total_simplicial id hzero)
  let N := faceMap (ofTotal f hlast) (of_total_simplicial f hlast)
  have path : EqvGen (· ≤ ·) M N :=
    OrdinaryContiguityLift.face_map_fence (of_total_simplicial id hzero)
      (of_total_simplicial f hlast) (vertex_chain hzero hlast chain)
  have start : M.comp cut ≤ (OrderEmbedding.subtype R).toOrderHom := by
    intro x
    change faceImage (ofTotal id hzero) (cut x).property ⊆ x.val.val
    rw [ofTotal_faceImage]
    change (cut x).val.image id ⊆ x.val.val
    simpa only [Finset.image_id] using below x
  have finish : N.comp cut = (faceInclusion gle).comp pre := by
    apply OrderHom.ext
    funext x
    apply Subtype.ext
    exact ofTotal_faceImage f hlast _ (cut x).property
  refine ⟨pre, .trans _ _ _ (.symm _ _ (.rel _ _ start)) ?_⟩
  rw [← finish]
  exact map_fence (fun m : Face D →o Face L => m.comp cut)
    (fun _ _ h => .rel _ _ (fun x => (OrderHom.le_def.mp h) (cut x))) path

private def faceColour {X : Type} {L : PreAbstractSimplicialComplex X}
    (c : X → Bool) (x : Face L) : Bool :=
  decide ((x.val.filter (fun v => c v = true)).Nonempty)

private def cutRed {X : Type} {L : PreAbstractSimplicialComplex X} (c : X → Bool) :
    {x : Face L // faceColour c x = true} →o Face (colourComplex L c) where
  toFun x :=
    ⟨x.val.val.filter (fun v => c v = true),
      (L.isRelLowerSet_faces x.val.property).2 (Finset.filter_subset _ _)
        (of_decide_eq_true x.property),
      fun _ hv => (Finset.mem_filter.mp hv).2⟩
  monotone' := fun _ _ h => Finset.filter_subset_filter _ h

private def cutBlue {X : Type} {L : PreAbstractSimplicialComplex X} (c : X → Bool) :
    {x : Face L // (!faceColour c x) = true} →o Face (colourComplex L (fun v => !c v)) where
  toFun x := by
    refine ⟨x.val.val, x.val.property, ?_⟩
    intro v hv
    cases hc : c v with
    | false => simp [hc]
    | true =>
      have h : faceColour c x.val = true :=
        decide_eq_true ⟨v, Finset.mem_filter.mpr ⟨hv, hc⟩⟩
      have hn := x.property
      change (!faceColour c x.val) = true at hn
      simp [h] at hn
  monotone' := fun _ _ h => h

private theorem graph_height {X : Type} {G : PreAbstractSimplicialComplex X}
    (graph : ∀ s ∈ G, s.card ≤ 2) {a b c : Face G} (hab : a < b) (hbc : b < c) :
    False := by
  have ha := Finset.card_pos.mpr (G.isRelLowerSet_faces a.property).1
  have hc := graph c.val c.property
  have h₁ : a.val.card < b.val.card := Finset.card_lt_card hab
  have h₂ : b.val.card < c.val.card := Finset.card_lt_card hbc
  have hb : 2 ≤ b.val.card := (Nat.succ_le_succ ha).trans (Nat.succ_le_of_lt h₁)
  have hthree : 3 ≤ c.val.card := (Nat.succ_le_succ hb).trans (Nat.succ_le_of_lt h₂)
  exact Nat.not_succ_le_self 2 (hthree.trans hc)

/-- With the contractible realization supplied, conical ambient red links and
the two induced old graphs give a stable categorical lower two-cover. -/
theorem two_cover_of_anchored_red_links (fresh : Fresh o J) (red : V → Bool)
    [ContractibleSpace (Space (relativeDerived (cone o J) J))]
    (hA : ∀ a ∈ colourComplex J red, a.card ≤ 2)
    (hB : ∀ b ∈ colourComplex J (fun v => !red v), b.card ≤ 2)
    (link : AnchoredRedLinks J red) :
    let P := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
      (finiteSpaceSubdivision P (depth + 2)).2 2 := by
  dsimp only
  let c := splitColour J o red
  let A := redGraph J o red
  let B := blueGraph J o red
  let aIncl : A ≤ K J o := fun _ h => h.1
  let bIncl : B ≤ K J o := fun _ h => h.1
  obtain ⟨redPath, redEnd⟩ := red_chain fresh red hB link
  obtain ⟨bluePath, blueEnd⟩ := blue_chain fresh red hB
  obtain ⟨aPre, aFence⟩ := fence_of_colour_chain (cutRed c)
    (fun _ => Finset.filter_subset _ _) (fun _ h => h.1) aIncl _ redPath redEnd
  obtain ⟨bPre, bFence⟩ := fence_of_colour_chain (cutBlue c)
    (fun _ => Finset.Subset.rfl) (fun _ h => h.1) bIncl _ bluePath blueEnd
  exact hasCategoricalCover_of_height_two_factors (K J o) (faceColour c)
    aPre (faceInclusion aIncl) bPre (faceInclusion bIncl) aFence bFence
    (fun _ _ _ => graph_height (redGraph_card red hA))
    (fun _ _ _ => graph_height (blueGraph_card fresh red hB))



/-- If both induced old colours are graphs and every blue edge has a conical
ambient red link, the relative derived cone admits a stable categorical
lower two-cover. -/
theorem two_cover_of_conical_edge_links (fresh : Fresh o J) (red : V → Bool)
    (hA : ∀ a ∈ colourComplex J red, a.card ≤ 2)
    (hB : ∀ b ∈ colourComplex J (fun v => !red v), b.card ≤ 2)
    (link : AnchoredRedLinks J red) :
    let P := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
      (finiteSpaceSubdivision P (depth + 2)).2 2 := by
  let : ContractibleSpace (Space (relativeDerived (cone o J) J)) :=
    transportContractibility _ _ _
      (D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization.contractibleSpace_relativeCone o J)
  exact two_cover_of_anchored_red_links fresh red hA hB link

end Finite

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover
