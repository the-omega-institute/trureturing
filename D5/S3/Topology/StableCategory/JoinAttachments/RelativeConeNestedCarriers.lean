/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nested carriers contract one colour through the apex and give a stable two-cover. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGraphTransfer

/-!
# Nested carriers in a relative derived cone

A contiguity chain in the retained base can finish at a selector from
nested faces anywhere in the ambient base. The induced red region of
the relative cone then admits a contiguity chain to the exterior vertex
labelled by the singleton apex.

For the Heegaard application, the red chain ends at a selector from
images of nested collar carriers in the blue spine. The blue chain
lands in the retained one-skeleton. The two-cover theorem below
consumes these finite combinatorial inputs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh cone augmented_downward)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open RelativeDerivedContiguity
open RelativeDerivedConeColours (ImagesContiguous extendColour)
open RelativeConeGraphTransfer (transferColour)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open OrdinaryCollarRetraction (colourComplex)
open RootedColourCover (has_categorical_cover_of_colour_fences)
open OrdinaryContiguityLift (ofTotal of_total_simplicial)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open MarkedNerveGraphAbsorption (hasCategoricalCover_of_height_two_factors)
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization
  (contractibleSpace_relativeCone)
open Relation (EqvGen ReflTransGen)

open private exterior exterior_contains_apex fixApex fixApex_id image_fixApex cone_image
  cone_image_outside cone_chain mixed_step vertex_chain categorical_of_image_chain from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
open private liftOld transfer_chain retainedGraph transfer_endpoint from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeGraphTransfer
open private faceInclusion faceColour cutRed cutBlue fence_of_colour_chain graph_height from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover
open private faceMap ofTotal_faceImage from
  D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private transportContractibility from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V]

private abbrev Labels (J : PreAbstractSimplicialComplex V) (o : V) :=
  OutsideFace (cone o J) J

private abbrev Vertices (J : PreAbstractSimplicialComplex V) (o : V) := V ⊕ Labels J o

private abbrev K (J : PreAbstractSimplicialComplex V) (o : V) :=
  relativeDerived (cone o J) J

/-- The induced subcomplex on old vertices of colour 1. -/
abbrev oldRed (J : PreAbstractSimplicialComplex V) (label : V → Fin 2) :=
  colourComplex J (fun v => decide (label v = 1))

private theorem decide_red_eq (i : Fin 2) : decide (i = 1) = !decide (i = 0) := by
  have values : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases values with rfl | rfl
  · simp [Fin.zero_ne_one]
  · simp [Ne.symm Fin.zero_ne_one]

/-- Old vertices of colour 1 and exterior labels with entirely colour-1 support. -/
def redRegion (J : PreAbstractSimplicialComplex V) (o : V) (label : V → Fin 2) :
    PreAbstractSimplicialComplex (Vertices J o) :=
  colourComplex (K J o) (fun v => !transferColour label v)

/-- A face assignment on source vertices that is nested on each source simplex.
Membership of a selected vertex in each carrier is given separately. -/
structure NestedFaceCarriers (B J : PreAbstractSimplicialComplex V) where
  carrier : V → Finset V
  face : ∀ x, ({x} : Finset V) ∈ B → carrier x ∈ J
  nested : ∀ s ∈ B, ∀ x ∈ s, ∀ y ∈ s, carrier x ⊆ carrier y ∨ carrier y ⊆ carrier x

variable {B J : PreAbstractSimplicialComplex V} {o : V}

private theorem vertex_face {s : Finset V} (hs : s ∈ B) {x : V} (hx : x ∈ s) :
    ({x} : Finset V) ∈ B :=
  (B.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x)

private theorem carrier_subset_of_card_le (η : NestedFaceCarriers B J)
    {s : Finset V} (hs : s ∈ B) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hcard : (η.carrier x).card ≤ (η.carrier y).card) : η.carrier x ⊆ η.carrier y := by
  rcases η.nested s hs x hx y hy with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hcard).symm.le

private theorem carrier_union_face (η : NestedFaceCarriers B J) {s : Finset V}
    (hs : AugmentedFace B s) : AugmentedFace J (s.biUnion η.carrier) := by
  rcases hs with rfl | hs
  · exact Or.inl (by simp)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s
    (fun y => (η.carrier y).card) (B.isRelLowerSet_faces hs).1
  have he : s.biUnion η.carrier = η.carrier x :=
    Finset.Subset.antisymm
      (Finset.biUnion_subset.mpr (fun y hy => carrier_subset_of_card_le η hs hy hx (hmax y hy)))
      (Finset.subset_biUnion_of_mem η.carrier hx)
  exact Or.inr (he.symm ▸ η.face x (vertex_face hs hx))

private def enlarged (fresh : Fresh o J) (η : NestedFaceCarriers B J) :
    Labels B o →o Labels J o :=
  ⟨fun p => exterior fresh ((p.val.erase o).biUnion η.carrier)
      (carrier_union_face η p.property.1.2),
    fun _ _ h => Finset.insert_subset_insert o
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset_erase o h))⟩

/-- The actual apex, represented as an exterior singleton carrier. -/
def apexVertex (fresh : Fresh o J) : Vertices J o :=
  Sum.inr (exterior fresh ∅ (Or.inl rfl))

private def vertexCarrier (fresh : Fresh o J) (η : NestedFaceCarriers B J) (x : V) :
    Labels J o :=
  if h : ({x} : Finset V) ∈ B then exterior fresh (η.carrier x) (Or.inr (η.face x h))
  else exterior fresh ∅ (Or.inl rfl)

private theorem vertexCarrier_val (fresh : Fresh o J) (η : NestedFaceCarriers B J)
    {x : V} (hx : ({x} : Finset V) ∈ B) :
    (vertexCarrier fresh η x).val = insert o (η.carrier x) := by
  rw [vertexCarrier, dif_pos hx] <;> rfl

private theorem old_subset_support (freshB : Fresh o B) {old : Finset V}
    {flag : Set (Labels B o)} (h : mixedSimplex B Subtype.val old flag)
    {p : Labels B o} (hp : p ∈ flag) : old ⊆ p.val.erase o := by
  intro x hx
  exact Finset.mem_erase.mpr
    ⟨fun he => freshB _ (h.1 ⟨x, hx⟩) (he ▸ hx), h.2.2 p hp hx⟩

private theorem disjSum_face {l : Finset V} {r : Finset (Labels J o)}
    (hne : (l.disjSum r).Nonempty)
    (h : mixedSimplex J Subtype.val l (r : Set (Labels J o))) : l.disjSum r ∈ K J o := by
  refine ⟨hne, ?_⟩
  simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum] using h

private theorem exterior_least (fresh : Fresh o J) (p : Labels J o) :
    exterior fresh ∅ (Or.inl rfl) ≤ p := by
  change insert o (∅ : Finset V) ⊆ p.val
  exact Finset.insert_subset_iff.mpr ⟨exterior_contains_apex p, Finset.empty_subset _⟩

private theorem apex_face (fresh : Fresh o J) : ({apexVertex fresh} : Finset (Vertices J o)) ∈
    K J o := by
  let p : Labels J o := exterior fresh ∅ (Or.inl rfl)
  have he : ({apexVertex fresh} : Finset (Vertices J o)) = (∅ : Finset V).disjSum {p} := by
    ext x
    cases x <;> simp [p, apexVertex]
  rw [he]
  have hp : Sum.inr p ∈ (∅ : Finset V).disjSum {p} :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self _)
  apply disjSum_face ⟨_, hp⟩
  refine ⟨fun h => (Finset.not_nonempty_empty h).elim, ?_, fun _ _ => Finset.empty_subset _⟩
  rw [Finset.coe_singleton]
  exact IsChain.singleton

private def migrationRow (fresh : Fresh o J) (η : NestedFaceCarriers B J)
    (f : V → V) (project : Labels J o → Labels B o) (n : ℕ) : Vertices J o → Vertices J o :=
  Sum.elim
    (fun x => if Fintype.card V < (η.carrier x).card + n
      then Sum.inr (vertexCarrier fresh η x) else Sum.inl (f x))
    (fun p => Sum.inr (enlarged fresh η (project p)))

/-- The two rows share a simplex whose old part uses vertices remaining
at time n and whose extra exterior labels use vertices moved by time n + 1.
The integer gap forces the old carriers to be contained in the new ones. -/
private theorem migration_step (fresh : Fresh o J) (freshB : Fresh o B)
    (η : NestedFaceCarriers B J) (f : V → V)
    (hbase : ∀ s ∈ B, s.image f ∈ J)
    (select : ∀ x, ({x} : Finset V) ∈ B → f x ∈ η.carrier x)
    (project : Labels J o → Labels B o) {A : PreAbstractSimplicialComplex (Vertices J o)}
    (source : ∀ s ∈ A, mixedSimplex B Subtype.val s.toLeft
      (project '' (s.toRight : Set (Labels J o)))) (n : ℕ) :
    ImagesContiguous A (K J o) (migrationRow fresh η f project n)
      (migrationRow fresh η f project (n + 1)) := by
  intro s hs
  let N := Fintype.card V
  let remaining := s.toLeft.filter (fun x => (η.carrier x).card + n ≤ N)
  let moved := s.toLeft.filter (fun x => N < (η.carrier x).card + (n + 1))
  let l := remaining.image f
  let r₁ := moved.image (vertexCarrier fresh η)
  let r₂ := s.toRight.image (enlarged fresh η ∘ project)
  let t := l.disjSum (r₁ ∪ r₂)
  have h := source s hs
  have vx {x : V} (hx : x ∈ s.toLeft) : ({x} : Finset V) ∈ B :=
    vertex_face (h.1 ⟨x, hx⟩) hx
  have moved_inside {x : V} (hx : x ∈ moved) {p : Labels J o} (hp : p ∈ s.toRight) :
      vertexCarrier fresh η x ≤ enlarged fresh η (project p) := by
    have hx' := (Finset.mem_filter.mp hx).1
    have hp' : project p ∈ project '' (s.toRight : Set (Labels J o)) := ⟨p, hp, rfl⟩
    change (vertexCarrier fresh η x).val ⊆ insert o (((project p).val.erase o).biUnion η.carrier)
    rw [vertexCarrier_val fresh η (vx hx')]
    exact Finset.insert_subset_insert o
      (Finset.subset_biUnion_of_mem _ (old_subset_support freshB h hp' hx'))
  have images_subset (k : ℕ) (hk₀ : n ≤ k) (hk₁ : k ≤ n + 1) :
      s.image (migrationRow fresh η f project k) ⊆ t := by
    intro z hz
    obtain ⟨(x | p), hx, rfl⟩ := Finset.mem_image.mp hz
    · have hx' := Finset.mem_toLeft.mpr hx
      by_cases hm : N < (η.carrier x).card + k
      · have hm' : N < (η.carrier x).card + (n + 1) :=
          hm.trans_le (Nat.add_le_add_left hk₁ _)
        have hMoved : x ∈ moved := Finset.mem_filter.mpr ⟨hx', hm'⟩
        change (if N < (η.carrier x).card + k
          then Sum.inr (vertexCarrier fresh η x) else Sum.inl (f x)) ∈ t
        rw [ite_eq_left hm]
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, hMoved, rfl⟩))
      · have hr : (η.carrier x).card + n ≤ N :=
          (Nat.add_le_add_left hk₀ _).trans (Nat.le_of_not_gt hm)
        have hRemaining : x ∈ remaining := Finset.mem_filter.mpr ⟨hx', hr⟩
        change (if N < (η.carrier x).card + k
          then Sum.inr (vertexCarrier fresh η x) else Sum.inl (f x)) ∈ t
        rw [ite_eq_right hm]
        exact Finset.inl_mem_disjSum.mpr
          (Finset.mem_image.mpr ⟨x, hRemaining, rfl⟩)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_toRight.mpr hx, rfl⟩))
  have hu := Finset.union_subset (images_subset n le_rfl (Nat.le_succ _))
    (images_subset (n + 1) (Nat.le_succ _) le_rfl)
  have hne : (s.image (migrationRow fresh η f project n) ∪
      s.image (migrationRow fresh η f project (n + 1))).Nonempty :=
    ((A.isRelLowerSet_faces hs).1.image (migrationRow fresh η f project n)).mono
      Finset.subset_union_left
  refine ((K J o).isRelLowerSet_faces (disjSum_face (l := l) (r := r₁ ∪ r₂)
    (hne.mono hu) ?_)).2 hu hne
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have hsub : l ⊆ s.toLeft.image f := Finset.image_subset_image (Finset.filter_subset _ _)
    have hface := hbase _ (h.1 (Finset.image_nonempty.mp (hn.mono hsub)))
    exact (J.isRelLowerSet_faces hface).2 hsub hn
  · rw [Finset.coe_union, isChain_union]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      change (vertexCarrier fresh η x).val ⊆ (vertexCarrier fresh η y).val ∨
        (vertexCarrier fresh η y).val ⊆ (vertexCarrier fresh η x).val
      rw [vertexCarrier_val fresh η (vx hx'), vertexCarrier_val fresh η (vx hy')]
      exact (η.nested _ (h.1 ⟨x, hx'⟩) x hx' y hy').imp
        (Finset.insert_subset_insert o) (Finset.insert_subset_insert o)
    · change IsChain (· ≤ ·) (↑(s.toRight.image (enlarged fresh η ∘ project)) : Set (Labels J o))
      rw [Finset.coe_image]
      simpa only [Set.image_image, Function.comp_def] using h.2.1.image (enlarged fresh η)
    · intro p hp q hq _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      exact Or.inl (moved_inside hx ha)
  · intro p hp z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx', hxBound⟩ := Finset.mem_filter.mp hx
    change (η.carrier x).card + n ≤ N at hxBound
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hy', hyBound⟩ := Finset.mem_filter.mp hy
      change N < (η.carrier y).card + (n + 1) at hyBound
      have hcard : (η.carrier x).card ≤ (η.carrier y).card :=
        Nat.le_of_add_le_add_right (hxBound.trans (Nat.le_of_lt_succ hyBound))
      have hsub := carrier_subset_of_card_le η (h.1 ⟨x, hx'⟩) hx' hy' hcard
      rw [vertexCarrier_val fresh η (vx hy')]
      exact Finset.mem_insert_of_mem (hsub (select x (vx hx')))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      have ha' : project a ∈ project '' (s.toRight : Set (Labels J o)) := ⟨a, ha, rfl⟩
      change f x ∈ insert o (((project a).val.erase o).biUnion η.carrier)
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨x, old_subset_support freshB h ha' hx', select x (vx hx')⟩)

private theorem pure_exterior_to_apex (fresh : Fresh o J)
    {A : PreAbstractSimplicialComplex (Vertices J o)} {g : Vertices J o → Vertices J o}
    (pure : ∀ x, ∃ p, g x = Sum.inr p)
    (simplicial : ∀ s ∈ A, s.image g ∈ K J o) :
    ImagesContiguous A (K J o) g (fun _ => apexVertex fresh) := by
  intro s hs
  let p : Labels J o := exterior fresh ∅ (Or.inl rfl)
  let u := s.image g
  let t := (∅ : Finset V).disjSum (insert p u.toRight)
  have hu : u ∈ K J o := simplicial s hs
  have ht : t ∈ K J o := by
    have hp : Sum.inr p ∈ t := Finset.inr_mem_disjSum.mpr (Finset.mem_insert_self _ _)
    apply disjSum_face ⟨_, hp⟩
    refine ⟨fun h => (Finset.not_nonempty_empty h).elim, ?_, fun _ _ => Finset.empty_subset _⟩
    rw [Finset.coe_insert]
    exact hu.2.2.1.insert (fun a _ _ => Or.inl (exterior_least fresh a))
  rw [Finset.image_const (A.isRelLowerSet_faces hs).1]
  refine (K J o).isRelLowerSet_faces ht |>.2 (Finset.union_subset ?_ ?_)
    ((A.isRelLowerSet_faces hs).1.image g |>.mono Finset.subset_union_left)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha⟩ := pure x
    rw [ha]
    have ha' : Sum.inr a ∈ u := by
      rw [← ha]
      exact Finset.mem_image_of_mem g hx
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_insert_of_mem (Finset.mem_toRight.mpr ha'))
  · exact Finset.singleton_subset_iff.mpr
      (Finset.inr_mem_disjSum.mpr (Finset.mem_insert_self _ _))

/-- The rank construction after the exterior supports have been identified
with source labels. Only labels occurring in source faces must be valid. -/
private theorem apex_chain_from_projected_supports (fresh : Fresh o J) (hBJ : B ≤ J)
    {A : PreAbstractSimplicialComplex (Vertices J o)}
    (project : Labels J o → Labels B o)
    (source : ∀ s ∈ A, mixedSimplex B Subtype.val s.toLeft
      (project '' (s.toRight : Set (Labels J o))))
    (initial : ReflTransGen (ImagesContiguous A (K J o)) id
      (Sum.map (fixApex o id) ((outsideFaceImage _
        (cone_image fresh (fun s hs => by simpa only [Finset.image_id] using
          (show s ∈ J from hBJ hs))) (cone_image_outside fresh id)) ∘ project)))
    (f : V → V) (contract : ReflTransGen (ImagesContiguous B J) id f)
    (η : NestedFaceCarriers B J)
    (select : ∀ x, ({x} : Finset V) ∈ B → f x ∈ η.carrier x) :
    ReflTransGen (ImagesContiguous A (K J o)) id (fun _ => apexVertex fresh) := by
  let P := Labels J o
  let Q := Labels B o
  let X := Vertices J o
  have freshB : Fresh o B := fun s hs => fresh s (hBJ hs)
  let R (u v : (V → V) × (Q →o P)) :=
    mixedContiguous B Subtype.val J Subtype.val u.1 v.1 u.2 v.2
  let combine (u : (V → V) × (Q →o P)) : X → X := Sum.map u.1 (u.2 ∘ project)
  have lift_step (u v : (V → V) × (Q →o P)) (h : R u v) :
      ImagesContiguous A (K J o) (combine u) (combine v) := by
    have splitLeft (s : Finset X) (f : V → V) (F : P → P) :
        (s.image (Sum.map f F)).toLeft = s.toLeft.image f := by
      ext x
      simp only [Finset.mem_toLeft, Finset.mem_image]
      constructor
      · rintro ⟨(y | p), hy, he⟩
        · exact ⟨y, hy, Sum.inl.inj he⟩
        · cases he
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Sum.inl y, hy, rfl⟩
    have splitRight (s : Finset X) (f : V → V) (F : P → P) :
        (s.image (Sum.map f F)).toRight = s.toRight.image F := by
      ext x
      simp only [Finset.mem_toRight, Finset.mem_image]
      constructor
      · rintro ⟨(y | p), hy, he⟩
        · cases he
        · exact ⟨p, hy, Sum.inr.inj he⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Sum.inr p, hp, rfl⟩
    intro s hs
    let t := s.image (combine u) ∪ s.image (combine v)
    change t.Nonempty ∧ mixedSimplex J Subtype.val t.toLeft (t.toRight : Set P)
    refine ⟨((A.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left, ?_⟩
    have left : t.toLeft = s.toLeft.image u.1 ∪ s.toLeft.image v.1 := by
      rw [← splitLeft s u.1 (u.2 ∘ project), ← splitLeft s v.1 (v.2 ∘ project)]
      ext x
      simp only [t, combine, Finset.mem_toLeft, Finset.mem_union]
    have right : t.toRight = s.toRight.image (u.2 ∘ project) ∪
        s.toRight.image (v.2 ∘ project) := by
      rw [← splitRight s u.1 (u.2 ∘ project), ← splitRight s v.1 (v.2 ∘ project)]
      ext x
      simp only [t, combine, Finset.mem_toRight, Finset.mem_union]
    rw [left, right, Finset.coe_union, Finset.coe_image, Finset.coe_image]
    have h' := h s.toLeft (project '' (s.toRight : Set P)) (source s hs)
    rw [Set.image_image, Set.image_image] at h'
    exact h'
  have hid (s : Finset V) (hs : s ∈ B) : s.image id ∈ J := by
    simpa only [Finset.image_id] using (show s ∈ J from hBJ hs)
  have hf (s : Finset V) (hs : s ∈ B) : s.image f ∈ J := by
    rcases contract.cases_tail with he | ⟨g, _, hgf⟩
    · simpa only [he, Finset.image_id] using (show s ∈ J from hBJ hs)
    · exact (J.isRelLowerSet_faces (hgf s hs)).2 Finset.subset_union_right
        ((B.isRelLowerSet_faces hs).1.image f)
  let first : Q →o P := outsideFaceImage _ (cone_image fresh hid) (cone_image_outside fresh id)
  let small : Q →o P := outsideFaceImage _ (cone_image fresh hf) (cone_image_outside fresh f)
  let g := fixApex o f
  have hchain : ReflTransGen R (fixApex o id, first) (g, small) :=
    cone_chain fresh freshB hid hf contract
  have lifted : ReflTransGen (ImagesContiguous A (K J o)) id (combine (g, small)) :=
    initial.trans
      (ReflTransGen.lift (r := R) (p := ImagesContiguous A (K J o))
        combine lift_step _ _ hchain)
  have hg (s : Finset V) (hs : s ∈ B) : s.image g ∈ J := by
    change s.image (fixApex o f) ∈ J
    rw [image_fixApex f (freshB s hs)]
    exact hf s hs
  have hselect (x : V) (hx : ({x} : Finset V) ∈ B) : g x ∈ η.carrier x := by
    have hne : x ≠ o := fun e => freshB _ hx (by simp [e])
    simpa [g, fixApex, hne] using select x hx
  let big := enlarged fresh η
  have hle (p : Q) : small p ≤ big p := by
    change p.val.image g ⊆ insert o ((p.val.erase o).biUnion η.carrier)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxo : x = o
    · subst x
      simp [g, fixApex]
    · have hx' := Finset.mem_erase.mpr ⟨hxo, hx⟩
      have hp := p.property.1.2.resolve_left (show (p.val.erase o).Nonempty from ⟨x, hx'⟩).ne_empty
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨x, hx', hselect x (vertex_face hp hx')⟩)
  have hinside (old : Finset V) (flag : Set Q)
      (h : mixedSimplex B Subtype.val old flag) (p : Q) (hp : p ∈ flag) :
      old.image g ⊆ (small p).val :=
    Finset.image_subset_image (h.2.2 p hp)
  let rank : Q → ℕ := fun p => p.val.card
  let N := Fintype.card V
  obtain ⟨H, hfirst, hlast, hstep⟩ := fixedBase_interpolation
    B (Subtype.val : Q → Finset V) J (Subtype.val : P → Finset V) (fun _ _ h => h)
    rank (fun _ _ h => Finset.card_lt_card h) N (fun _ => Finset.card_le_univ _)
    g big small hle hg hinside
  have interp (n : ℕ) : ReflTransGen (ImagesContiguous A (K J o))
      (combine (g, H n)) (combine (g, H 0)) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have backwards : R (g, H (n + 1)) (g, H n) := by
        intro old flag h
        change mixedSimplex J Subtype.val (old.image g ∪ old.image g)
          (H (n + 1) '' flag ∪ H n '' flag)
        rw [Set.union_comm]
        exact hstep n old flag h
      exact (ReflTransGen.single (lift_step _ _ backwards)).trans ih
  have enlarged_chain := interp (N + 1)
  rw [hlast, hfirst] at enlarged_chain
  let row := migrationRow fresh η g project
  have start_row : row 0 = combine (g, big) := by
    funext x
    cases x with
    | inl v =>
      have hc : ¬ Fintype.card V < (η.carrier v).card := not_lt_of_ge (Finset.card_le_univ _)
      simp [row, migrationRow, combine, hc]
    | inr p => rfl
  have hrow := migration_step fresh freshB η g hg hselect project (A := A)
    source
  have migrate (n : ℕ) : ReflTransGen (ImagesContiguous A (K J o)) (row 0) (row n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (hrow n)
  have moved := migrate (N + 1)
  rw [start_row] at moved
  have pure (x : X) : ∃ p, row (N + 1) x = Sum.inr p := by
    cases x with
    | inl v =>
      refine ⟨vertexCarrier fresh η v, ?_⟩
      have hc : Fintype.card V < (η.carrier v).card + (N + 1) := by
        dsimp only [N]
        exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      simp only [row, migrationRow, Sum.elim_inl, if_pos hc]
    | inr p => exact ⟨big (project p), rfl⟩
  have terminal (s : Finset X) (hs : s ∈ A) : s.image (row (N + 1)) ∈ K J o :=
    ((K J o).isRelLowerSet_faces (hrow N s hs)).2 Finset.subset_union_right
      ((A.isRelLowerSet_faces hs).1.image _)
  exact ((lifted.trans enlarged_chain).trans moved).tail
    (pure_exterior_to_apex fresh pure terminal)

/-- Contract a mixed region through the apex using nested carriers on its old
part. The exterior projection has values in the relative cone on B, is
pointwise contained in the original carrier, and retains the incident old
vertices. In particular, induced colour subcomplexes admit this projection. -/
theorem apex_chain_of_nested_carriers (fresh : Fresh o J) (hBJ : B ≤ J)
    {A : PreAbstractSimplicialComplex (Vertices J o)}
    (source : ∀ s ∈ A, mixedSimplex B Subtype.val s.toLeft
      (s.toRight : Set (Labels J o)))
    (project : Labels J o →o Labels B o)
    (project_le : ∀ p, (project p).val ⊆ p.val)
    (inside_project : ∀ (old : Finset V) (flag : Set (Labels J o)),
      mixedSimplex B Subtype.val old flag → ∀ p ∈ flag, old ⊆ (project p).val)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous B J) id f)
    (η : NestedFaceCarriers B J)
    (select : ∀ x, ({x} : Finset V) ∈ B → f x ∈ η.carrier x) :
    ReflTransGen (ImagesContiguous A (K J o)) id (fun _ => apexVertex fresh) := by
  let P := Labels J o
  let Q := Labels B o
  let X := Vertices J o
  have freshB : Fresh o B := fun s hs => fresh s (hBJ hs)
  have projected (old : Finset V) (flag : Set P)
      (h : mixedSimplex B Subtype.val old flag) :
      mixedSimplex B Subtype.val old (project '' flag) := by
    refine ⟨h.1, h.2.1.image project, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact inside_project old flag h p hp
  have hid (s : Finset V) (hs : s ∈ B) : s.image id ∈ J := by
    simpa only [Finset.image_id] using (show s ∈ J from hBJ hs)
  let first : Q →o P := outsideFaceImage _ (cone_image fresh hid) (cone_image_outside fresh id)
  -- Trim in increasing carrier cardinality, fixing the old vertices.
  let original : P →o P := ⟨id, fun _ _ h => h⟩
  let trimmed : P →o P := first.comp project
  have trimmed_val (p : P) : (trimmed p).val = (project p).val := by
    change (project p).val.image (fixApex o id) = (project p).val
    rw [fixApex_id, Finset.image_id]
  have trimmed_le (p : P) : trimmed p ≤ original p := by
    change (trimmed p).val ⊆ p.val
    rw [trimmed_val]
    exact project_le p
  have inside_trimmed (old : Finset V) (flag : Set P)
      (h : mixedSimplex B Subtype.val old flag) (p : P) (hp : p ∈ flag) :
      old.image id ⊆ (trimmed p).val := by
    rw [Finset.image_id, trimmed_val]
    exact inside_project old flag h p hp
  obtain ⟨H₀, hfirst₀, hlast₀, hstep₀⟩ := fixedBase_interpolation
    B (Subtype.val : P → Finset V) J (Subtype.val : P → Finset V) (fun _ _ h => h)
    (fun p => p.val.card) (fun _ _ h => Finset.card_lt_card h)
    (Fintype.card V) (fun _ => Finset.card_le_univ _)
    id original trimmed trimmed_le hid inside_trimmed
  have reach (n : ℕ) : ReflTransGen (ImagesContiguous A (K J o))
      (Sum.map id (H₀ 0)) (Sum.map id (H₀ n)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (mixed_step source (hstep₀ n))
  have hidentity : (Sum.map id original : X → X) = id := by
    funext x
    cases x <;> rfl
  have initial : ReflTransGen (ImagesContiguous A (K J o)) id
      (Sum.map (fixApex o id) (first ∘ project)) := by
    have hreach := reach (Fintype.card V + 1)
    rw [hfirst₀, hlast₀, hidentity] at hreach
    rw [fixApex_id]
    exact hreach
  exact apex_chain_from_projected_supports fresh hBJ project
    (fun s hs => projected _ _ (source s hs)) initial f contract η select

/-- The projection to an induced old colour keeps precisely the vertices of
that colour in each exterior support. Empty supports represent the apex. -/
private theorem colour_apex_chain_of_nested_carriers (fresh : Fresh o J)
    (label : V → Fin 2) (i : Fin 2)
    {A : PreAbstractSimplicialComplex (Vertices J o)}
    (source : ∀ s ∈ A, mixedSimplex (colourComplex J (fun v => decide (label v = i)))
      Subtype.val s.toLeft (s.toRight : Set (Labels J o)))
    (f : V → V)
    (contract : ReflTransGen
      (ImagesContiguous (colourComplex J (fun v => decide (label v = i))) J) id f)
    (η : NestedFaceCarriers (colourComplex J (fun v => decide (label v = i))) J)
    (select : ∀ x, ({x} : Finset V) ∈ colourComplex J (fun v => decide (label v = i)) →
      f x ∈ η.carrier x) :
    ReflTransGen (ImagesContiguous A (K J o)) id (fun _ => apexVertex fresh) := by
  let B := colourComplex J (fun v => decide (label v = i))
  let P := Labels J o
  let support (p : P) := (p.val.erase o).filter (fun v => decide (label v = i) = true)
  have hBJ : B ≤ J := fun _ hs => hs.1
  have freshB : Fresh o B := fun s hs => fresh s hs.1
  have supportFace (p : P) : AugmentedFace B (support p) := by
    have h : AugmentedFace J (support p) :=
      augmented_downward p.property.1.2 (Finset.filter_subset _ _)
    rcases h with he | hb
    · exact Or.inl he
    · exact Or.inr ⟨hb, fun _ hx => (Finset.mem_filter.mp hx).2⟩
  let project : P →o Labels B o :=
    ⟨fun p => exterior freshB (support p) (supportFace p), fun _ _ h =>
      Finset.insert_subset_insert o (Finset.filter_subset_filter _ (Finset.erase_subset_erase o h))⟩
  have project_le (p : P) : (project p).val ⊆ p.val := by
    change insert o (support p) ⊆ p.val
    exact Finset.insert_subset_iff.mpr ⟨exterior_contains_apex p,
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)⟩
  have inside_project (old : Finset V) (flag : Set P)
      (h : mixedSimplex B Subtype.val old flag) (p : P) (hp : p ∈ flag) :
      old ⊆ (project p).val := by
    intro x hx
    have hb := h.1 ⟨x, hx⟩
    have hne : x ≠ o := fun e => freshB _ hb (e ▸ hx)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, h.2.2 p hp hx⟩, hb.2 x hx⟩)
  exact apex_chain_of_nested_carriers fresh hBJ source project project_le inside_project f
    contract η select

/-- Lift the old chain, enlarge the exterior carriers, and migrate the old
vertices in decreasing carrier cardinality. The resulting chain ends at
the actual apex even when the selected carriers use the complementary colour. -/
theorem red_apex_chain_of_nested_carriers (fresh : Fresh o J) (label : V → Fin 2)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x) :
    ReflTransGen (ImagesContiguous (redRegion J o label) (K J o))
      id (fun _ => apexVertex fresh) := by
  refine colour_apex_chain_of_nested_carriers fresh label 1 ?_ f contract η select
  intro s hs
  have h : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) :=
    hs.1
  refine ⟨fun hn => ⟨h.2.1 hn, ?_⟩, h.2.2⟩
  intro x hx
  change decide (label x = 1) = true
  rw [decide_red_eq]
  exact hs.2 (.inl x) (Finset.mem_toLeft.mp hx)

/-- Nested-carrier certificates for both old colours give a categorical lower
two-cover after one ordinary subdivision of the relative cone face poset. -/
theorem two_cover_of_relative_cone_both_nested_carriers
    (J : PreAbstractSimplicialComplex V) (o : V) (fresh : Fresh o J) (label : V → Fin 2)
    (contracts : ∀ i : Fin 2, ∃ f : V → V,
      ReflTransGen (ImagesContiguous (colourComplex J (fun v => decide (label v = i))) J)
        id f ∧
      ∃ η : NestedFaceCarriers (colourComplex J (fun v => decide (label v = i))) J,
        ∀ x, ({x} : Finset V) ∈ colourComplex J (fun v => decide (label v = i)) →
          f x ∈ η.carrier x) :
    HasCategoricalCover
      (PartialOrder.NonemptyFiniteChains (Face (relativeDerived (cone o J) J))) 2 := by
  let c : Vertices J o → Fin 2 := extendColour label
  apply has_categorical_cover_of_colour_fences c
  intro i
  obtain ⟨f, contract, η, select⟩ := contracts i
  let A := colourComplex (K J o) (fun x => decide (c x = i))
  have source (s : Finset (Vertices J o)) (hs : s ∈ A) :
      mixedSimplex (colourComplex J (fun v => decide (label v = i)))
        Subtype.val s.toLeft (s.toRight : Set (Labels J o)) := by
    have h : s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (Labels J o)) :=
      hs.1
    refine ⟨fun hn => ⟨h.2.1 hn, ?_⟩, h.2.2⟩
    intro x hx
    exact hs.2 (.inl x) (Finset.mem_toLeft.mp hx)
  exact categorical_of_image_chain c i (apexVertex fresh) (apex_face fresh)
    (colour_apex_chain_of_nested_carriers fresh label i source f contract η select)

/-- The relative cone on a subcomplex using the ambient old and exterior labels. -/
def embeddedSubcone (B J : PreAbstractSimplicialComplex V) (o : V) :
    PreAbstractSimplicialComplex (Vertices J o) where
  faces := {s | s ∈ K J o ∧ AugmentedFace B s.toLeft ∧
    ∀ p ∈ s.toRight, AugmentedFace B (p.val.erase o)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hold, hext⟩
    have down := (K J o).isRelLowerSet_faces hs
    exact ⟨down.1, fun t hts hne =>
      ⟨down.2 hts hne, augmented_downward hold (Finset.toLeft_subset_toLeft hts),
        fun p hp => hext p (Finset.toRight_subset_toRight hts hp)⟩⟩

/-- The nested-carrier contraction applies to a subcone even when its
retained base omits edges between retained vertices. -/
theorem embedded_subcone_apex_chain (fresh : Fresh o J) (hBJ : B ≤ J)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous B J) id f)
    (η : NestedFaceCarriers B J)
    (select : ∀ x, ({x} : Finset V) ∈ B → f x ∈ η.carrier x) :
    ReflTransGen (ImagesContiguous (embeddedSubcone B J o) (K J o))
      id (fun _ => apexVertex fresh) := by
  let P := Labels J o
  let Q := Labels B o
  have freshB : Fresh o B := fun s hs => fresh s (hBJ hs)
  let project (p : P) : Q := if h : AugmentedFace B (p.val.erase o)
    then exterior freshB _ h else exterior freshB ∅ (Or.inl rfl)
  have support (s : Finset (Vertices J o)) (hs : s ∈ embeddedSubcone B J o)
      (p : P) (hp : p ∈ s.toRight) : (project p).val = p.val := by
    dsimp only [project]
    rw [dite_eq_left (hs.2.2 p hp)]
    exact Finset.insert_erase (exterior_contains_apex p)
  have hid (s : Finset V) (hs : s ∈ B) : s.image id ∈ J := by
    simpa only [Finset.image_id] using (show s ∈ J from hBJ hs)
  let first : Q →o P := outsideFaceImage _ (cone_image fresh hid) (cone_image_outside fresh id)
  have initialStep : ImagesContiguous (embeddedSubcone B J o) (K J o) id
      (Sum.map (fixApex o id) (first ∘ project)) := by
    intro s hs
    have same : s.image (Sum.map (fixApex o id) (first ∘ project)) = s := by
      apply Finset.image_congr (g := id) _ |>.trans Finset.image_id
      rintro (x | p) hx
      · simp [fixApex_id]
      · change Sum.inr (first (project p)) = Sum.inr p
        apply congrArg (Sum.inr : P → Vertices J o)
        apply Subtype.ext
        change (project p).val.image (fixApex o id) = p.val
        rw [fixApex_id, Finset.image_id]
        exact support s hs p (Finset.mem_toRight.mpr hx)
    rw [same, Finset.image_id, Finset.union_self]
    exact hs.1
  apply apex_chain_from_projected_supports (A := embeddedSubcone B J o) fresh hBJ
    project ?_ (.single initialStep) f contract η select
  intro s hs
  have original : mixedSimplex J Subtype.val s.toLeft (s.toRight : Set P) := hs.1.2
  refine ⟨fun hn => hs.2.1.resolve_left hn.ne_empty, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (congrArg project h)
    have h := original.2.1 hp hq hpq
    change (project p).val ⊆ (project q).val ∨ (project q).val ⊆ (project p).val
    rw [support s hs p hp, support s hs q hq]
    exact h
  · rintro _ ⟨p, hp, rfl⟩
    rw [support s hs p hp]
    exact original.2.2 p hp

private theorem fence_at_apex (fresh : Fresh o J)
    {A : PreAbstractSimplicialComplex (Vertices J o)} (hAK : A ≤ K J o)
    {R : Set (Face (K J o))} (cut : R →o Face A)
    (same : ∀ s, (cut s).val = s.val.val)
    (chain : ReflTransGen (ImagesContiguous A (K J o)) id (fun _ => apexVertex fresh)) :
    EqvGen (· ≤ ·) (OrderEmbedding.subtype R).toOrderHom
      (OrderHom.const R (⟨{apexVertex fresh}, apex_face fresh⟩ : Face (K J o))) := by
  let last : Vertices J o → Vertices J o := fun _ => apexVertex fresh
  have hid (s : Finset (Vertices J o)) (hs : s ∈ A) : s.image id ∈ K J o := by
    simpa only [Finset.image_id] using (show s ∈ K J o from hAK hs)
  have hlast (s : Finset (Vertices J o)) (hs : s ∈ A) : s.image last ∈ K J o := by
    rw [Finset.image_const (A.isRelLowerSet_faces hs).1]
    exact apex_face fresh
  let L := faceMap (ofTotal id hid) (of_total_simplicial id hid)
  let T := faceMap (ofTotal last hlast) (of_total_simplicial last hlast)
  have path : EqvGen (· ≤ ·) L T :=
    OrdinaryContiguityLift.face_map_fence (of_total_simplicial id hid)
      (of_total_simplicial last hlast) (vertex_chain hid hlast chain)
  have hstart : L.comp cut = (OrderEmbedding.subtype R).toOrderHom := by
    apply OrderHom.ext
    funext s
    apply Subtype.ext
    exact (ofTotal_faceImage id hid _ (cut s).property).trans
      (Finset.image_id.trans (same s))
  have hend : T.comp cut = OrderHom.const R
      (⟨{apexVertex fresh}, apex_face fresh⟩ : Face (K J o)) := by
    apply OrderHom.ext
    funext s
    apply Subtype.ext
    exact (ofTotal_faceImage last hlast _ (cut s).property).trans
      (Finset.image_const (A.isRelLowerSet_faces (cut s).property).1 _)
  rw [← hstart, ← hend]
  exact map_fence (fun m : Face A →o Face (K J o) => m.comp cut)
    (fun _ _ h => .rel _ _ (fun s => (OrderHom.le_def.mp h) (cut s))) path

/-- An embedded relative subcone with a nested-carrier selector is categorical
in the ambient cone face poset. -/
theorem embedded_subcone_categorical (fresh : Fresh o J) (hBJ : B ≤ J)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous B J) id f)
    (η : NestedFaceCarriers B J)
    (select : ∀ x, ({x} : Finset V) ∈ B → f x ∈ η.carrier x) :
    Categorical {s : Face (K J o) | s.val ∈ embeddedSubcone B J o} := by
  let R : Set (Face (K J o)) := {s | s.val ∈ embeddedSubcone B J o}
  let cut : R →o Face (embeddedSubcone B J o) :=
    ⟨fun s => ⟨s.val.val, s.property⟩, fun _ _ h => h⟩
  exact ⟨⟨{apexVertex fresh}, apex_face fresh⟩,
    fence_at_apex (A := embeddedSubcone B J o) fresh (fun _ hs => hs.1) cut (fun _ => rfl)
      (embedded_subcone_apex_chain fresh hBJ f contract η select)⟩

/-- The red induced face region is categorical in the first relative cone. -/
theorem red_relative_cone_categorical (fresh : Fresh o J) (label : V → Fin 2)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x) :
    Categorical {s : Face (K J o) | s.val ∈ redRegion J o label} := by
  let R : Set (Face (K J o)) := {s | s.val ∈ redRegion J o label}
  let cut : R →o Face (redRegion J o label) :=
    ⟨fun s => ⟨s.val.val, s.property⟩, fun _ _ h => h⟩
  exact ⟨⟨{apexVertex fresh}, apex_face fresh⟩,
    fence_at_apex (A := redRegion J o label) fresh (fun _ hs => hs.1) cut (fun _ => rfl)
      (red_apex_chain_of_nested_carriers fresh label f contract η select)⟩

/-- The nested-carrier contraction and the complementary retained graph
factor give a stable categorical lower two-cover. -/
theorem two_cover_of_relative_cone_nested_carriers
    (J : PreAbstractSimplicialComplex V) (o : V) (fresh : Fresh o J) (label : V → Fin 2)
    (f : V → V) (contract : ReflTransGen (ImagesContiguous (oldRed J label) J) id f)
    (η : NestedFaceCarriers (oldRed J label) J)
    (select : ∀ x, ({x} : Finset V) ∈ oldRed J label → f x ∈ η.carrier x)
    (g : V → V)
    (graph_chain : ReflTransGen
      (ImagesContiguous (colourComplex J (fun v => decide (label v = 0))) J) id g)
    (graph_card : ∀ s ∈ colourComplex J (fun v => decide (label v = 0)), (s.image g).card ≤ 2) :
    let L := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision L (depth + 2)).1
      (finiteSpaceSubdivision L (depth + 2)).2 2 := by
  dsimp only
  let c := transferColour (J := J) (o := o) label
  let G := retainedGraph J o
  let gle : G ≤ K J o := fun _ hs => retainedBase_le (cone o J) J hs.1
  obtain ⟨pre, graphFence⟩ := fence_of_colour_chain (cutRed c)
    (fun _ => Finset.filter_subset _ _) (fun _ h => h.1) gle (liftOld label g)
    (transfer_chain fresh label graph_chain) (transfer_endpoint fresh label graph_chain graph_card)
  have apexFence := fence_at_apex (A := redRegion J o label) fresh (fun _ hs => hs.1) (cutBlue c) (fun _ => rfl)
    (red_apex_chain_of_nested_carriers fresh label f contract η select)
  let : ContractibleSpace (Space (K J o)) :=
    transportContractibility _ _ _ (contractibleSpace_relativeCone o J)
  exact hasCategoricalCover_of_height_two_factors (K J o) (faceColour c)
    pre (faceInclusion gle) (OrderHom.const _ (0 : Fin 1))
    (OrderHom.const (Fin 1) ⟨{apexVertex fresh}, apex_face fresh⟩)
    graphFence apexFence (fun _ _ _ => graph_height (G := G) (fun _ hs => hs.2))
    (by
      intro u v _ huv _
      exact (ne_of_lt huv) (Subsingleton.elim u v))

private theorem image_transport {W : Type} (q : W → V) (u : W → W) (i : V → W)
    (s : Finset V) :
    s.image (q ∘ u ∘ i) = ((s.image i).image u).image q := by
  simp only [Finset.image_image, Function.comp_assoc]

private theorem project_colour_chain {W : Type}
    {A J : PreAbstractSimplicialComplex V} {B L : PreAbstractSimplicialComplex W}
    (q : W → V) (i : V → W) (q_i : q ∘ i = id)
    (q_face : ∀ s ∈ L, s.image q ∈ J) (i_face : ∀ s ∈ A, s.image i ∈ B)
    {f : W → W} (path : ReflTransGen (ImagesContiguous B L) id f) :
    ReflTransGen (ImagesContiguous A J) id (q ∘ f ∘ i) := by
  let transport : (W → W) → (V → V) := fun u => q ∘ u ∘ i
  have step (u v : W → W) (h : ImagesContiguous B L u v) :
      ImagesContiguous A J (transport u) (transport v) := by
    intro s hs
    change s.image (q ∘ u ∘ i) ∪ s.image (q ∘ v ∘ i) ∈ J
    rw [image_transport, image_transport, ← Finset.image_union]
    exact q_face _ (h _ (i_face s hs))
  have lifted := ReflTransGen.lift
    (r := ImagesContiguous B L) (p := ImagesContiguous A J) transport step _ _ path
  change ReflTransGen (ImagesContiguous A J) (transport id) (transport f) at lifted
  have start : transport id = id := by simpa only [transport, Function.id_comp] using q_i
  rw [start] at lifted
  exact lifted

/-- A simplicial projection transports the nested-carrier certificate using a
separate section on each induced colour. -/
theorem two_cover_of_relative_cone_nested_carriers_of_projection {W : Type}
    {W : Type} [Fintype W]
    (J : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (o : V) (fresh : Fresh o J) (labelJ : V → Fin 2) (labelL : W → Fin 2)
    (q : W → V) (q_face : ∀ s ∈ L, s.image q ∈ J)
    (iRed iBlue : V → W)
    (q_iRed : q ∘ iRed = id) (q_iBlue : q ∘ iBlue = id)
    (iRed_face : ∀ s ∈ oldRed J labelJ, s.image iRed ∈ oldRed L labelL)
    (iBlue_face : ∀ s ∈ colourComplex J (fun v => decide (labelJ v = 0)),
      s.image iBlue ∈ colourComplex L (fun w => decide (labelL w = 0)))
    (fL : W → W)
    (red_chainL : ReflTransGen (ImagesContiguous (oldRed L labelL) L) id fL)
    (ηL : NestedFaceCarriers (oldRed L labelL) L)
    (selectL : ∀ y, ({y} : Finset W) ∈ oldRed L labelL → fL y ∈ ηL.carrier y)
    (gL : W → W)
    (blue_chainL : ReflTransGen
      (ImagesContiguous (colourComplex L (fun w => decide (labelL w = 0))) L) id gL)
    (graph_cardL : ∀ s ∈ colourComplex L (fun w => decide (labelL w = 0)),
      (s.image gL).card ≤ 2) :
    ∃ depth : ℕ, @HasCategoricalCover
      (finiteSpaceSubdivision (Face (relativeDerived (cone o J) J)) (depth + 2)).1
      (finiteSpaceSubdivision (Face (relativeDerived (cone o J) J)) (depth + 2)).2 2 := by
  have red_chainJ := project_colour_chain q iRed q_iRed q_face iRed_face red_chainL
  have blue_chainJ := project_colour_chain q iBlue q_iBlue q_face iBlue_face blue_chainL
  let ηJ : NestedFaceCarriers (oldRed J labelJ) J :=
    { carrier := fun x => (ηL.carrier (iRed x)).image q
      face := by
        intro x hx
        have hxi : ({iRed x} : Finset W) ∈ oldRed L labelL := by
          simpa only [Finset.image_singleton] using iRed_face ({x} : Finset V) hx
        exact q_face _ (ηL.face (iRed x) hxi)
      nested := by
        intro s hs x hx y hy
        have hsL := iRed_face s hs
        have hxi : iRed x ∈ s.image iRed :=
          Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hyi : iRed y ∈ s.image iRed :=
          Finset.mem_image.mpr ⟨y, hy, rfl⟩
        rcases ηL.nested (s.image iRed) hsL (iRed x) hxi (iRed y) hyi with h | h
        · exact Or.inl (Finset.image_subset_image h)
        · exact Or.inr (Finset.image_subset_image h) }

  have selectJ : ∀ x, ({x} : Finset V) ∈ oldRed J labelJ →
      (q ∘ fL ∘ iRed) x ∈ ηJ.carrier x := by
    intro x hx
    have hxi : ({iRed x} : Finset W) ∈ oldRed L labelL := by
      simpa only [Finset.image_singleton] using iRed_face ({x} : Finset V) hx
    change q (fL (iRed x)) ∈ (ηL.carrier (iRed x)).image q
    exact Finset.mem_image.mpr ⟨fL (iRed x), selectL (iRed x) hxi, rfl⟩

  have graph_cardJ :
      ∀ s ∈ colourComplex J (fun v => decide (labelJ v = 0)),
        (s.image (q ∘ gL ∘ iBlue)).card ≤ 2 := by
    intro s hs
    have hsL := iBlue_face s hs
    rw [image_transport]
    exact Finset.card_image_le.trans (graph_cardL _ hsL)

  exact two_cover_of_relative_cone_nested_carriers J o fresh labelJ
    ((q ∘ fL ∘ iRed)) red_chainJ ηJ selectJ
    (q ∘ gL ∘ iBlue) blue_chainJ graph_cardJ

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers
