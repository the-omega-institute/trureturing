/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSelectorContraction
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeSelectorContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Radial selector contractions give bounded ordinary-depth covers of relative cones. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours
import D5.S3.Topology.StableCategory.SubdivisionCarriers.SelectorCarrierNormalForm

/-! Radial contiguities on the ordinary subdivision of a relative derived cone. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSelectorContraction

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone AugmentedFace)
open RelativeDerivedContiguity (OutsideFace mixedSimplex relativeDerived)
open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (sd Contiguous faceImage vertexOfFace subdividedVertex)
open RelativeConeFacePartition (AugFace old exteriorIso coneFaceIso)
open RelativeDerivedConeColours (ImagesContiguous)
open OrdinaryContiguityLift (Simplicial ofTotal of_total_simplicial subdivide lift_chain
  comp_chains)
open BarycentricNeighborhoodIteration (iteratedAmbient)
open GraphSubdivisionIntervals (originalSupport originalSupport_mem)
open TerminalCarrierIteration (chooseSelectorStep selectorIterate selectorIterate_mem
  selector_naturality originalSupport_mono)
open SubdivisionCarriers.SelectorCarrierNormalForm (selector_compares_to_subdivision)
open private subdivide_simplicial identity_simplicial from
  D5.S3.Topology.StableCategory.TerminalCarrierIteration
open private constant_face_image from D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open Relation (ReflTransGen EqvGen)
open BarycentricBaseRigidity (skeleton)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision transfer_lower_cover)
open OrderComplexNullhomotopy (orderComplex orderVertex)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift (comp_image includeSubcomplex)
open OrdinarySubdivisionMap (iterate)
open TerminalCarrierIteration (subdivision_connected)
open PartialOrder (NonemptyFiniteChains)
open private image from D5.S3.Topology.OrdinarySubdivisionMap
open private inclusion_image identity_at_depth from
  D5.S3.Topology.StableCategory.TetrahedralCategoricalCover
open private orderComplex_face_eq_sd from
  D5.S3.Topology.StableCategory.MaximumProjectionRealization
open private throughCarrier_rounds contract_factor initial_factor finite_at_depth from
  D5.S3.Topology.StableCategory.TetrahedralRepeatedRefinement
open private extendColour extendColour_image order_image collar_factor empty_colour_fence
  orderComplex_rank_of_no_three from D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption
open RelativeConeFacePartition (ConeFace LowSupport low_height LabelRow identityRow
  categorical_of_label_fence UpperBase upperBaseInclusion)
open private oldOnly augRank augRank_strict augmentFace augFace_ne_bot_iff from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
open private chain_union_eq from D5.S3.Topology.GraphSubdivisionIntervals
open private vertex_chain from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeDerivedConeColours

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

local instance augFaceBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

private abbrev Carrier (J : PreAbstractSimplicialComplex V) (o : V) := OutsideFace (cone o J) J
private abbrev Complex (J : PreAbstractSimplicialComplex V) (o : V) := relativeDerived (cone o J) J

private def support (p : Face (Complex J o)) : Finset V := p.val.toLeft

private def radial (fresh : Fresh o J) (p : Face (Complex J o)) : (Carrier J o) :=
  (exteriorIso fresh).symm (old (coneFaceIso fresh p))

private theorem radial_val (fresh : Fresh o J) (p : Face (Complex J o)) :
    (radial fresh p).val = insert o (support p) := rfl

private theorem support_mono {p q : Face (Complex J o)} (h : p ≤ q) :
    support p ⊆ support q := Finset.toLeft_subset_toLeft h

private def selected (p : Face (Complex J o)) : V ⊕ (Carrier J o) :=
  if h : (support p).Nonempty then Sum.inl h.choose else p.property.1.choose

private theorem selected_mem (p : Face (Complex J o)) :
    selected p ∈ p.val := by
  unfold selected
  split
  · rename_i h
    exact Finset.mem_toLeft.mp h.choose_spec
  · exact p.property.1.choose_spec

private def row (fresh : Fresh o J) (n : ℕ) (p : Face (Complex J o)) : V ⊕ (Carrier J o) :=
  if n < (support p).card then Sum.inr (radial fresh p) else selected p

private theorem row_old (fresh : Fresh o J) {n : ℕ} {p : Face (Complex J o)}
    {v : V} (h : row fresh n p = Sum.inl v) :
    v ∈ support p ∧ (support p).card ≤ n := by
  by_cases hn : n < (support p).card
  · simp [row, hn] at h
  · have hm : selected p ∈ p.val := selected_mem p
    rw [show selected p = Sum.inl v from by simpa [row, hn] using h] at hm
    exact ⟨Finset.mem_toLeft.mpr hm, Nat.le_of_not_lt hn⟩

private theorem row_exterior (fresh : Fresh o J) {n : ℕ} {p : Face (Complex J o)}
    {a : (Carrier J o)} (h : row fresh n p = Sum.inr a) :
    (a = radial fresh p ∧ n < (support p).card) ∨
      (a ∈ p.val.toRight ∧ support p = ∅) := by
  by_cases hn : n < (support p).card
  · exact Or.inl ⟨(Sum.inr.inj (by simpa only [row, ite_eq_left hn] using h)).symm, hn⟩
  · have he : selected p = Sum.inr a := by simpa [row, hn] using h
    have hm := selected_mem p
    rw [he] at hm
    refine Or.inr ⟨Finset.mem_toRight.mpr hm, ?_⟩
    by_contra hne
    simp [selected, Finset.nonempty_iff_ne_empty.mpr hne] at he

private theorem comparable {s : Finset (Face (Complex J o))}
    (hs : s ∈ sd (Complex J o)) {p q : Face (Complex J o)} (hp : p ∈ s) (hq : q ∈ s) :
    p ≤ q ∨ q ≤ p := by
  rcases eq_or_ne p q with rfl | h
  · exact Or.inl le_rfl
  · exact (hs.2.1 hp hq h).imp LT.lt.le LT.lt.le

private theorem pure_before {p q : Face (Complex J o)}
    (hp : support p = ∅) (hq : (support q).Nonempty) (h : p ≤ q ∨ q ≤ p) : p ≤ q := by
  rcases h with h | h
  · exact h
  · have he := (hq.mono (support_mono h)).ne_empty
    exact (he hp).elim

private theorem radial_comparable (fresh : Fresh o J) {p q : Face (Complex J o)}
    (h : p ≤ q ∨ q ≤ p) : radial fresh p ≤ radial fresh q ∨ radial fresh q ≤ radial fresh p := by
  have mono {a b : Face (Complex J o)} (hab : a ≤ b) : radial fresh a ≤ radial fresh b := by
    change (radial fresh a).val ⊆ (radial fresh b).val
    rw [radial_val, radial_val]
    exact Finset.insert_subset_insert o (support_mono hab)
  exact h.imp mono mono

private theorem radial_below_pure (fresh : Fresh o J)
    {p q : Face (Complex J o)} {a : (Carrier J o)}
    (hp : (support p).Nonempty) (hq : support q = ∅) (ha : a ∈ q.val.toRight)
    (h : p ≤ q ∨ q ≤ p) : radial fresh p ≤ a := by
  have hqp := pure_before hq hp h.symm
  have hmem : a ∈ p.val.toRight := Finset.toRight_subset_toRight hqp ha
  have hin := p.property.2.2.2 a hmem
  change (radial fresh p).val ⊆ a.val
  rw [radial_val]
  have hapo : o ∈ a.val := by
    have he := (exteriorIso fresh).symm_apply_apply a
    have hev := congrArg Subtype.val he
    change insert o (a.val.erase o) = a.val at hev
    rw [← hev]
    exact Finset.mem_insert_self _ _
  exact Finset.insert_subset_iff.mpr ⟨hapo, hin⟩

-- On a chain the two adjacent rows have nested exterior labels.
private theorem adjacent_exterior (fresh : Fresh o J)
    {s : Finset (Face (Complex J o))}
    (hs : s ∈ sd (Complex J o)) {p q : Face (Complex J o)} (hp : p ∈ s) (hq : q ∈ s)
    {i j : ℕ} {a b : (Carrier J o)} (ha : row fresh i p = Sum.inr a) (hb : row fresh j q = Sum.inr b) :
    a ≤ b ∨ b ≤ a := by
  have h := comparable hs hp hq
  rcases row_exterior fresh ha with ⟨rfl, hpa⟩ | ⟨hpa, hepa⟩
  · rcases row_exterior fresh hb with ⟨rfl, hqb⟩ | ⟨hqb, heqb⟩
    · exact radial_comparable fresh h
    · exact Or.inl (radial_below_pure fresh (Finset.card_pos.mp (Nat.zero_lt_of_lt hpa))
        heqb hqb h)
  · rcases row_exterior fresh hb with ⟨rfl, hqb⟩ | ⟨hqb, heqb⟩
    · exact Or.inr (radial_below_pure fresh (Finset.card_pos.mp (Nat.zero_lt_of_lt hqb))
        hepa hpa h.symm)
    · have both {p q : Face (Complex J o)} (h : p ≤ q) (ha : a ∈ p.val.toRight)
          (hb : b ∈ q.val.toRight) : a ≤ b ∨ b ≤ a := by
        by_cases he : a = b
        · exact Or.inl he.le
        · exact q.property.2.2.1 (Finset.toRight_subset_toRight h ha) hb he
      rcases h with h | h
      · exact both h hpa hqb
      · by_cases he : a = b
        · exact Or.inl he.le
        · exact p.property.2.2.1 hpa (Finset.toRight_subset_toRight h hqb) he

-- Rank separation in adjacent rows allows equality of the old supports at the moved rank.
private theorem adjacent_inside (fresh : Fresh o J)
    {s : Finset (Face (Complex J o))} (hs : s ∈ sd (Complex J o))
    {p q : Face (Complex J o)} (hp : p ∈ s) (hq : q ∈ s) {i j n : ℕ}
    (hi : i ≤ n + 1) (hj : n ≤ j) {v : V} {a : (Carrier J o)}
    (hv : row fresh i p = Sum.inl v) (ha : row fresh j q = Sum.inr a) :
    v ∈ a.val := by
  obtain ⟨hvp, hr⟩ := row_old fresh hv
  have hc := comparable hs hp hq
  rcases row_exterior fresh ha with ⟨rfl, hrq⟩ | ⟨haq, heq⟩
  · have hcard : (support p).card ≤ (support q).card :=
      hr.trans (hi.trans (Nat.succ_le_of_lt (lt_of_le_of_lt hj hrq)))
    have hsub : support p ⊆ support q := by
      rcases hc with h | h
      · exact support_mono h
      · exact (Finset.eq_of_subset_of_card_le (support_mono h) hcard).ge
    rw [radial_val]
    exact Finset.mem_insert_of_mem (hsub hvp)
  · have hqp := pure_before heq ⟨v, hvp⟩ hc.symm
    exact p.property.2.2.2 a (Finset.toRight_subset_toRight hqp haq) hvp

private theorem row_pair (fresh : Fresh o J) (n : ℕ) :
    ImagesContiguous (sd (Complex J o)) (Complex J o) (row fresh (n + 1)) (row fresh n) := by
  intro s hs
  let t := s.image (row fresh (n + 1)) ∪ s.image (row fresh n)
  have hne : t.Nonempty := (hs.1.image _).mono Finset.subset_union_left
  have member (x : V ⊕ (Carrier J o)) (hx : x ∈ t) :
      ∃ p ∈ s, ∃ i : ℕ, n ≤ i ∧ i ≤ n + 1 ∧ row fresh i p = x := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact ⟨p, hp, n + 1, Nat.le_succ _, le_rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact ⟨p, hp, n, le_rfl, Nat.le_succ _, rfl⟩
  change t.Nonempty ∧ mixedSimplex J Subtype.val t.toLeft (t.toRight : Set (Carrier J o))
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro hn
    obtain ⟨m, hm, hmax⟩ := chain_union_eq hs
    have hsub : t.toLeft ⊆ support m := by
      intro v hv
      obtain ⟨p, hp, i, _, _, he⟩ := member (.inl v) (Finset.mem_toLeft.mp hv)
      have hpm : p ≤ m := by
        change p.val ⊆ m.val
        rw [← hmax]
        exact Finset.subset_biUnion_of_mem Subtype.val hp
      exact support_mono hpm (row_old fresh he).1
    exact (J.isRelLowerSet_faces (m.property.2.1 (hn.mono hsub))).2 hsub hn
  · intro a ha b hb _
    obtain ⟨p, hp, i, _, _, he⟩ := member (.inr a) (Finset.mem_toRight.mp ha)
    obtain ⟨q, hq, j, _, _, hf⟩ := member (.inr b) (Finset.mem_toRight.mp hb)
    exact adjacent_exterior fresh hs hp hq he hf
  · intro a ha v hv
    obtain ⟨p, hp, i, _, hi, he⟩ := member (.inl v) (Finset.mem_toLeft.mp hv)
    obtain ⟨q, hq, j, hj, _, hf⟩ := member (.inr a) (Finset.mem_toRight.mp ha)
    exact adjacent_inside fresh hs hp hq hi hj he hf

/-- The exterior vertex indexed by the empty old support. -/
def apex (fresh : Fresh o J) : V ⊕ (Carrier J o) :=
  Sum.inr ((exteriorIso fresh).symm ⟨∅, Or.inl rfl⟩)

private theorem apex_face (fresh : Fresh o J) :
    ({apex fresh} : Finset (V ⊕ (Carrier J o))) ∈ (Complex J o) := by
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  change mixedSimplex J Subtype.val ({apex fresh} : Finset (V ⊕ (Carrier J o))).toLeft
    (({apex fresh} : Finset (V ⊕ (Carrier J o))).toRight : Set (Carrier J o))
  have hl : ({apex fresh} : Finset (V ⊕ (Carrier J o))).toLeft = ∅ := by
    ext v
    simp [Finset.mem_toLeft, apex]
  have hr : ({apex fresh} : Finset (V ⊕ (Carrier J o))).toRight =
      {(exteriorIso fresh).symm ⟨∅, Or.inl rfl⟩} := by
    ext v
    simp [Finset.mem_toRight, apex]
  rw [hl, hr, Finset.coe_singleton]
  exact ⟨fun h => (Finset.not_nonempty_empty h).elim, IsChain.singleton, by simp⟩

private theorem final_row (fresh : Fresh o J) :
    ImagesContiguous (sd (Complex J o)) (Complex J o) (row fresh 0) (fun _ => apex fresh) := by
  intro s hs
  have h0 : s.image (row fresh 0) ∈ (Complex J o) :=
    ((Complex J o).isRelLowerSet_faces (row_pair fresh 0 s hs)).2
      Finset.subset_union_right (hs.1.image _)
  let t := s.image (row fresh 0)
  have no_old : t.toLeft = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hv)
    obtain ⟨hm, hr⟩ := row_old fresh hp
    exact Nat.not_lt_zero _ ((Finset.card_pos.mpr ⟨v, hm⟩).trans_le hr)
  rw [Finset.image_const hs.1]
  change (t ∪ {apex fresh}).Nonempty ∧ mixedSimplex J Subtype.val (t ∪ {apex fresh}).toLeft
    ((t ∪ {apex fresh}).toRight : Set (Carrier J o))
  let a : (Carrier J o) := (exteriorIso fresh).symm ⟨∅, Or.inl rfl⟩
  have hleft : (t ∪ {apex fresh}).toLeft = ∅ := by
    ext v
    simp only [Finset.mem_toLeft, Finset.mem_union, Finset.mem_singleton, apex,
      Sum.inl_ne_inr, or_false]
    rw [← Finset.mem_toLeft, no_old]
  have hright : (t ∪ {apex fresh}).toRight = t.toRight ∪ {a} := by
    ext v
    simp [Finset.mem_toRight, apex, a]
  rw [hleft, hright, Finset.coe_union, Finset.coe_singleton]
  refine ⟨Finset.Nonempty.mono Finset.subset_union_right (Finset.singleton_nonempty _),
    by simp, ?_, by simp⟩
  have least (b : (Carrier J o)) : a ≤ b := by
    calc
      a ≤ (exteriorIso fresh).symm (exteriorIso fresh b) :=
        (exteriorIso fresh).symm.monotone (Finset.empty_subset _)
      _ = b := (exteriorIso fresh).symm_apply_apply b
  intro b hb c hc hne
  rcases hb with hb | hb
  · rcases hc with hc | hc
    · exact h0.2.2.1 hb hc hne
    · rw [Set.mem_singleton_iff.mp hc]
      exact Or.inr (least b)
  · rw [Set.mem_singleton_iff.mp hb]
    exact Or.inl (least c)

private theorem supported_step (f g : Face (Complex J o) → V ⊕ (Carrier J o))
    (hf : ∀ p, f p ∈ p.val) (hg : ∀ p, g p ∈ p.val) :
    ImagesContiguous (sd (Complex J o)) (Complex J o) f g := by
  intro s hs
  obtain ⟨m, hm, hmax⟩ := chain_union_eq hs
  refine ((Complex J o).isRelLowerSet_faces m.property).2 ?_
    ((hs.1.image f).mono Finset.subset_union_left)
  apply Finset.union_subset
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [← hmax]
    exact Finset.mem_biUnion.mpr ⟨p, hp, hf p⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [← hmax]
    exact Finset.mem_biUnion.mpr ⟨p, hp, hg p⟩

/-- Every supported last-vertex selector of the ordinary subdivision of the
relative derived cone contracts by actual simplicial contiguities. -/
theorem supported_selector_contracts (fresh : Fresh o J)
    (f : Face (Complex J o) → V ⊕ (Carrier J o)) (hf : ∀ p, f p ∈ p.val) :
    ReflTransGen (ImagesContiguous (sd (Complex J o)) (Complex J o)) f (fun _ => apex fresh) := by
  have start : row fresh (Fintype.card V) = selected := by
    funext p
    exact ite_eq_right (Nat.not_lt_of_ge (Finset.card_le_univ (support p)))
  have reach (n : ℕ) : ReflTransGen (ImagesContiguous (sd (Complex J o)) (Complex J o))
      (row fresh n) (row fresh 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ReflTransGen.single (row_pair fresh n)).trans ih
  exact ((ReflTransGen.single (supported_step f selected hf selected_mem)).trans
    (start ▸ reach (Fintype.card V))).tail (final_row fresh)


/-- The actual apex as a vertex of the relative-derived complex. -/
def apexVertex (fresh : Fresh o J) : Vertex (Complex J o) :=
  ⟨apex fresh, apex_face fresh⟩

private theorem selector_image (f : Face (Complex J o) → V ⊕ Carrier J o)
    (hf : ∀ p, f p ∈ p.val) : ∀ s ∈ sd (Complex J o), s.image f ∈ Complex J o := by
  intro s hs
  exact ((Complex J o).isRelLowerSet_faces (supported_step f f hf hf s hs)).2
    Finset.subset_union_left (hs.1.image _)

/-- The selector contraction expressed in the vertex-map contiguity API. -/
theorem supported_vertex_selector_contracts (fresh : Fresh o J)
    (f : Vertex (sd (Complex J o)) → Vertex (Complex J o))
    (hf : ∀ p, (f p).val ∈ p.val.val) :
    ReflTransGen Contiguous f (fun _ => apexVertex fresh) := by
  let f' (p : Face (Complex J o)) := (f (vertexOfFace _ p)).val
  have hf' (p) : f' p ∈ p.val := hf (vertexOfFace _ p)
  have hc (s : Finset (Face (Complex J o))) (hs : s ∈ sd (Complex J o)) :
      s.image (fun _ => apex fresh) ∈ Complex J o := by
    rw [Finset.image_const hs.1]
    exact apex_face fresh
  have chain := vertex_chain (selector_image f' hf') hc
    (supported_selector_contracts fresh f' hf')
  have he : ofTotal f' (selector_image f' hf') = f := by
    funext x
    apply Subtype.ext
    rfl
  rw [he] at chain
  exact chain

/-- All supported selectors from the second ordinary subdivision to the first
contract to the retained apex, by lifting the radial contraction once. -/
theorem supported_second_selector_contracts (fresh : Fresh o J)
    (f : Vertex (sd (sd (Complex J o))) → Vertex (sd (Complex J o)))
    (hf : ∀ p, (f p).val ∈ p.val.val) :
    ReflTransGen Contiguous f (fun _ => subdividedVertex (apexVertex fresh)) := by
  let s := chooseSelectorStep (Complex J o) 0
  let : Finite (iteratedAmbient (Complex J o) (0 + 1)).1 := by
    change Finite (Face (Complex J o))
    infer_instance
  have hc : Simplicial (fun _ : Vertex (sd (Complex J o)) => apexVertex fresh) := by
    intro u hu
    rw [constant_face_image]
    exact apex_face fresh
  have lift := lift_chain s.simplicial hc (supported_vertex_selector_contracts fresh s.map s.member)
  have endpoint : subdivide (fun _ : Vertex (sd (Complex J o)) => apexVertex fresh) hc =
      (fun _ => subdividedVertex (apexVertex fresh)) := by
    funext v
    apply Subtype.ext
    apply Subtype.ext
    exact constant_face_image (apexVertex fresh) v.val.property
  rw [endpoint] at lift
  exact (selector_compares_to_subdivision (Complex J o) s.map s.simplicial s.member f hf).trans lift

/-- An arbitrary simplicial parameter map into the first ordinary subdivision
contracts after one further parameter subdivision, uniformly in the parameter. -/
theorem parameter_selector_contracts (fresh : Fresh o J)
    {U : Type} (G : PreAbstractSimplicialComplex U)
    (g : Vertex G → Vertex (sd (Complex J o))) (hg : Simplicial g)
    (s : Vertex (sd G) → Vertex G) (hs : ∀ p, (s p).val ∈ p.val.val) :
    ReflTransGen Contiguous (g ∘ s) (fun _ => subdividedVertex (apexVertex fresh)) := by
  let q := chooseSelectorStep (sd (Complex J o)) 0
  exact (ReflTransGen.single (selector_naturality g hg s q.map hs q.member)).trans
    (comp_chains (subdivide g hg) id (subdivide_simplicial g hg) (identity_simplicial _)
      (supported_second_selector_contracts fresh q.map q.member))

/-- The same fixed-target contraction works for original-support selectors
at every positive parameter depth. -/
theorem iterated_parameter_selector_contracts (fresh : Fresh o J)
    {U : Type} (G : PreAbstractSimplicialComplex U)
    (g : Vertex G → Vertex (sd (Complex J o))) (hg : Simplicial g)
    (n : ℕ) (hn : 1 ≤ n) (s : Vertex (iteratedAmbient G n).2 → Vertex G)
    (hs : ∀ p, (s p).val ∈ originalSupport G n {p.val}) :
    ReflTransGen Contiguous (g ∘ s) (fun _ => subdividedVertex (apexVertex fresh)) := by
  let steps := chooseSelectorStep G
  let pick := selectorIterate G steps
  have reach (m : ℕ) : ReflTransGen Contiguous (g ∘ (pick (m+1)).val)
      (fun _ => subdividedVertex (apexVertex fresh)) := by
    induction m with
    | zero => exact parameter_selector_contracts fresh G g hg (steps 0).map (steps 0).member
    | succ m ih =>
      exact comp_chains (steps (m+1)).map id (steps (m+1)).simplicial
        (identity_simplicial _) ih
  have near : Contiguous (g ∘ s) (g ∘ (pick n).val) := by
    intro t ht
    have htop := originalSupport_mem n ht
    have inside (select : Vertex (iteratedAmbient G n).2 → Vertex G)
        (mem : ∀ p, (select p).val ∈ originalSupport G n {p.val}) :
        faceImage (g ∘ select) ht ⊆ faceImage g htop := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := (mem_faceImage_iff (g ∘ select) ht x).mp hx
      exact (mem_faceImage_iff g htop _).mpr ⟨select p,
        originalSupport_mono G n (Finset.singleton_subset_iff.mpr hp) (mem p), rfl⟩
    exact ((sd (Complex J o)).isRelLowerSet_faces (hg _ htop)).2
      (Finset.union_subset (inside s hs) (inside (pick n).val (selectorIterate_mem G steps n)))
      ((((iteratedAmbient G n).2.isRelLowerSet_faces ht).1.attach.image _).mono
        Finset.subset_union_left)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (ReflTransGen.single near).trans (reach m)


private theorem radial_connected (fresh : Fresh o J) :
    ∀ x y : Vertex (Complex J o), (skeleton (Complex J o)).Reachable x y := by
  let K := Complex J o
  let pick := chooseSelectorStep K 0
  have path := supported_vertex_selector_contracts fresh pick.map pick.member
  have eval {f g : Vertex (sd K) → Vertex K} (h : ReflTransGen Contiguous f g)
      (u : Vertex (sd K)) : (skeleton K).Reachable (f u) (g u) := by
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail a b _ hab ih =>
      apply ih.trans
      by_cases he : a u = b u
      · rw [he]
      · apply SimpleGraph.Adj.reachable
        refine ⟨he, ?_⟩
        have hh := hab {u.val} u.property
        refine (K.isRelLowerSet_faces hh).2 ?_ (Finset.insert_nonempty _ _)
        apply Finset.insert_subset_iff.mpr
        refine ⟨Finset.mem_union_left _ ?_, Finset.singleton_subset_iff.mpr
          (Finset.mem_union_right _ ?_)⟩
        · exact (mem_faceImage_iff a u.property _).mpr ⟨u, Finset.mem_singleton_self _, rfl⟩
        · exact (mem_faceImage_iff b u.property _).mpr ⟨u, Finset.mem_singleton_self _, rfl⟩
  have toApex (x : Vertex K) : (skeleton K).Reachable x (apexVertex fresh) := by
    let u := subdividedVertex x
    have he : pick.map u = x := Subtype.ext (Finset.mem_singleton.mp (pick.member u))
    exact he ▸ eval path u
  intro x y
  exact (toApex x).trans (toApex y).symm

private theorem cover_depth_five_nonempty (fresh : Fresh o J)
    {Q R : Type} [Finite Q] [Finite R] [PartialOrder Q] [PartialOrder R]
    [Nonempty Q] [Nonempty R]
    (colour : Face (Complex J o) → Bool)
    (preQ : {x : Face (Complex J o) // colour x = true} →o Q)
    (postQ : Q →o Face (Complex J o))
    (preR : {x : Face (Complex J o) // (!colour x) = true} →o R)
    (postR : R →o Face (Complex J o))
    (fenceQ : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face (Complex J o) | colour x = true}).toOrderHom
      (postQ.comp preQ))
    (fenceR : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face (Complex J o) | (!colour x) = true}).toOrderHom
      (postR.comp preR))
    (rankQ : Q → Fin 2) (properQ : ∀ s ∈ orderComplex Q, Set.InjOn rankQ (s : Set Q))
    (rankR : R → Fin 2) (properR : ∀ s ∈ orderComplex R, Set.InjOn rankR (s : Set R)) :
    @HasCategoricalCover (finiteSpaceSubdivision (Face (Complex J o)) 5).1
      (finiteSpaceSubdivision (Face (Complex J o)) 5).2 2 := by
  let K := Complex J o
  let D := sd K
  let G := orderComplex Q
  let H := orderComplex R
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨r₀⟩ := ‹Nonempty R›
  let qBase : Vertex G := orderVertex q
  let rBase : Vertex H := orderVertex r₀
  let inc := inclusion_image (le_refl D)
  let l := extendColour colour preQ q
  let r := extendColour (fun x => !colour x) preR r₀
  let g : Q → Face K := postQ
  let h : R → Face K := postR
  have hl := extendColour_image colour preQ q
  have hr := extendColour_image (fun x => !colour x) preR r₀
  have hg (s) (hs : s ∈ G) : image s g ∈ D := by
    change image s postQ ∈ sd K
    rw [← orderComplex_face_eq_sd]
    exact order_image postQ s hs
  have hh (s) (hs : s ∈ H) : image s h ∈ D := by
    change image s postR ∈ sd K
    rw [← orderComplex_face_eq_sd]
    exact order_image postR s hs
  have left := collar_factor colour preQ postQ q fenceQ
  have right := collar_factor (fun x => !colour x) preR postR r₀ fenceR
  have connected : ∀ x y : Vertex D, (skeleton D).Reachable x y :=
    subdivision_connected K (radial_connected fresh) 1
  obtain ⟨qColour, ⟨F⟩, ⟨E⟩⟩ := throughCarrier_rounds id inc g hg h hh
    rankQ properQ rankR properR qBase rBase connected colour
    (initial_factor (D := colourComplex D colour) id l g (fun s hs => inc s hs.1) hl hg left)
    (initial_factor (D := colourComplex D (fun x => !colour x)) id r h
      (fun s hs => inc s hs.1) hr hh right) 1
  let b := subdividedVertex (apexVertex fresh)
  have lc := contract_factor G D rankQ properQ g hg qBase 1 4 3 rfl 1 le_rfl b
    (iterated_parameter_selector_contracts fresh G (ofTotal g hg) (of_total_simplicial g hg)) F
  have rc := contract_factor H D rankR properR h hh rBase 1 4 3 rfl 1 le_rfl b
    (iterated_parameter_selector_contracts fresh H (ofTotal h hh) (of_total_simplicial h hh)) E
  let B := (iteratedAmbient D 3).2
  let := finite_at_depth D 3
  let label (x : (iteratedAmbient D 3).1) : Fin 2 := if qColour x then 1 else 0
  have eq1 : (fun x => decide (label x = 1)) = qColour := by
    funext x
    cases h : qColour x <;> simp [label, h]
  have eq0 : (fun x => decide (label x = 0)) = (fun x => !qColour x) := by
    funext x
    cases h : qColour x <;> simp [label, h]
  apply transfer_lower_cover 3 2
  change HasCategoricalCover
    (NonemptyFiniteChains (Face (iteratedAmbient (orderComplex (Face K)) 3).2)) 2
  rw [orderComplex_face_eq_sd K]
  apply InducedCategoricalCover.has_categorical_cover_of_partition (K := B) label
  intro k
  refine ⟨BarycentricBaseRigidity.retainedVertex 3 b, ?_⟩
  have eq : ofTotal (K := colourComplex B (fun x => decide (label x = k)))
      (iterate id inc 3).val (fun s hs => (iterate id inc 3).property s hs.1) =
      includeSubcomplex (show colourComplex B (fun x => decide (label x = k)) ≤ B
        from fun _ hs => hs.1) := by
    funext v
    exact Subtype.ext (congrFun (identity_at_depth D inc 3) v.val)
  rw [← eq]
  fin_cases k
  · exact eq0.symm ▸ rc
  · exact eq1.symm ▸ lc

/-- The depth-five cover transfer for two finite height-two order factors
of the actual relative-derived cone. Empty factors are allowed. -/
theorem depth_five_cover_of_height_two_factors (fresh : Fresh o J)
    {Q R : Type} [Finite Q] [Finite R] [PartialOrder Q] [PartialOrder R]
    (colour : Face (Complex J o) → Bool)
    (preQ : {x : Face (Complex J o) // colour x = true} →o Q)
    (postQ : Q →o Face (Complex J o))
    (preR : {x : Face (Complex J o) // (!colour x) = true} →o R)
    (postR : R →o Face (Complex J o))
    (fenceQ : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face (Complex J o) | colour x = true}).toOrderHom
      (postQ.comp preQ))
    (fenceR : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face (Complex J o) | (!colour x) = true}).toOrderHom
      (postR.comp preR))
    (heightQ : ∀ ⦃a b c : Q⦄, a < b → b < c → False)
    (heightR : ∀ ⦃a b c : R⦄, a < b → b < c → False) :
    @HasCategoricalCover (finiteSpaceSubdivision (Face (Complex J o)) 5).1
      (finiteSpaceSubdivision (Face (Complex J o)) 5).2 2 := by
  obtain ⟨rankQ, properQ⟩ := orderComplex_rank_of_no_three heightQ
  obtain ⟨rankR, properR⟩ := orderComplex_rank_of_no_three heightR
  let anchor : Face (Complex J o) := ⟨{apex fresh}, apex_face fresh⟩
  let pointRank : Fin 1 → Fin 2 := fun _ => 0
  have pointProper (s : Finset (Fin 1)) : Set.InjOn pointRank (s : Set (Fin 1)) :=
    fun _ _ _ _ _ => Subsingleton.elim _ _
  by_cases hQ : Nonempty Q <;> by_cases hR : Nonempty R
  · exact cover_depth_five_nonempty fresh colour preQ postQ preR postR fenceQ fenceR
      rankQ properQ rankR properR
  · let : IsEmpty R := not_nonempty_iff.mp hR
    exact cover_depth_five_nonempty fresh colour preQ postQ (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) fenceQ (empty_colour_fence _ anchor preR)
      rankQ properQ pointRank (fun s _ => pointProper s)
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact cover_depth_five_nonempty fresh colour (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) preR postR (empty_colour_fence _ anchor preQ) fenceR
      pointRank (fun s _ => pointProper s) rankR properR
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    let : IsEmpty R := not_nonempty_iff.mp hR
    exact cover_depth_five_nonempty fresh colour (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) (OrderHom.const _ 0) (OrderHom.const (Fin 1) anchor)
      (empty_colour_fence _ anchor preQ) (empty_colour_fence _ anchor preR)
      pointRank (fun s _ => pointProper s) pointRank (fun s _ => pointProper s)

private theorem depth_five_cover_of_upper_categorical (fresh : Fresh o J)
    (upper : Categorical {x : ConeFace (AugFace J) |
      ¬ (0 < augRank J (old x) ∧ augRank J (old x) ≤ 2)}) :
    @HasCategoricalCover (finiteSpaceSubdivision (Face (Complex J o)) 5).1
      (finiteSpaceSubdivision (Face (Complex J o)) 5).2 2 := by
  let K := Complex J o
  let e := coneFaceIso fresh
  let rank := augRank J
  have strictRank : StrictMono rank := augRank_strict J
  have bottomRank : rank (⊥ : AugFace J) = 0 := rfl
  let colour : Face K → Bool := fun x =>
    decide (0 < rank (old (e x)) ∧ rank (old (e x)) ≤ 2)
  let Q := LowSupport rank
  let U : Set (ConeFace (AugFace J)) := {x | ¬ (0 < rank (old x) ∧ rank (old x) ≤ 2)}
  let lowPre : {x : Face K // colour x = true} →o Q :=
    ⟨fun x => ⟨old (e x.val), of_decide_eq_true x.property⟩,
      fun _ _ h => (e.monotone h).1⟩
  let back : ConeFace (AugFace J) →o Face K := ⟨e.symm, e.symm.monotone⟩
  let lowPost : Q →o Face K := back.comp (oldOnly rank bottomRank)
  let highIn : {x : Face K // (!colour x) = true} →o U :=
    ⟨fun x => ⟨e x.val, by
      change ¬ (0 < rank (old (e x.val)) ∧ rank (old (e x.val)) ≤ 2)
      intro hx
      have hc : colour x.val = true := decide_eq_true hx
      simpa only [hc, Bool.not_true, Bool.false_eq_true] using x.property⟩,
      fun _ _ h => e.monotone h⟩
  obtain ⟨point, contract⟩ := upper
  let highPre : {x : Face K // (!colour x) = true} →o Fin 1 := OrderHom.const _ 0
  let highPost : Fin 1 →o Face K := OrderHom.const _ (e.symm point)
  have lowFence : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom
      (lowPost.comp lowPre) := by
    apply EqvGen.symm
    apply EqvGen.rel
    intro x
    apply e.le_iff_le.mp
    change e (e.symm (oldOnly rank bottomRank (lowPre x))) ≤ e x.val
    rw [e.apply_symm_apply]
    exact ⟨le_rfl, Finset.empty_subset _⟩
  have highFence : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom
      (highPost.comp highPre) := by
    let transfer := fun f : U →o ConeFace (AugFace J) => back.comp (f.comp highIn)
    have transferFence {f g : U →o ConeFace (AugFace J)} (h : EqvGen (· ≤ ·) f g) :
        EqvGen (· ≤ ·) (transfer f) (transfer g) := by
      induction h with
      | rel f g hfg => exact .rel _ _ (fun x => e.symm.monotone (hfg (highIn x)))
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
    have first : transfer (OrderEmbedding.subtype U).toOrderHom =
        (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom := by
      apply OrderHom.ext
      funext x
      exact e.symm_apply_apply x.val
    have last : transfer (OrderHom.const U point) = highPost.comp highPre := rfl
    have path := transferFence (show EqvGen (· ≤ ·) (OrderEmbedding.subtype U).toOrderHom
      (OrderHom.const U point) from contract)
    rwa [first, last] at path
  exact depth_five_cover_of_height_two_factors fresh colour lowPre lowPost highPre highPost
    lowFence highFence (fun _ _ _ h₁ h₂ => low_height rank strictRank h₁ h₂) (by
      intro a b _ hab _
      exact (ne_of_lt hab) (Subsingleton.elim a b))


/-- An upper-base incidence fence ending at singleton faces gives a
categorical lower two-cover at ordinary depth five of the original cone face poset. -/
theorem two_cover_of_upper_base_fence_depth_five (fresh : Fresh o J)
    (f : UpperBase J →o Face J)
    (hf : EqvGen (· ≤ ·) (upperBaseInclusion J) f)
    (single : ∀ s, (f s).val.card = 1) :
    @HasCategoricalCover (finiteSpaceSubdivision (Face (Complex J o)) 5).1
      (finiteSpaceSubdivision (Face (Complex J o)) 5).2 2 := by
  let rank := augRank J
  let U : Set (ConeFace (AugFace J)) := {x | ¬ (0 < rank (old x) ∧ rank (old x) ≤ 2)}
  let extend (h : UpperBase J →o Face J) : AugFace J →o AugFace J :=
    ⟨fun s => if hs : 3 ≤ s.val.card then augmentFace J (h ⟨s, hs⟩) else ⊥, by
      intro a b hab
      by_cases ha : 3 ≤ a.val.card
      · have hb := ha.trans (Finset.card_le_card hab)
        simp only [dite_eq_left ha, dite_eq_left hb]
        exact (augmentFace J).monotone (h.monotone (show (⟨a, ha⟩ : UpperBase J) ≤ ⟨b, hb⟩ from hab))
      · simp only [dite_eq_right ha, bot_le]⟩
  let liftRow (h : UpperBase J →o Face J) : LabelRow U :=
    ⟨extend h, by
      intro x hx
      have hp : 0 < rank (old x.val) :=
        Finset.card_pos.mpr ((augFace_ne_bot_iff _).mp hx)
      have hc : 3 ≤ (old x.val).val.card :=
        Nat.succ_le_of_lt (lt_of_not_ge (fun hh => x.property ⟨hp, hh⟩))
      change (if hs : 3 ≤ (old x.val).val.card then
        augmentFace J (h ⟨old x.val, hs⟩) else ⊥) ≠ ⊥
      rw [dite_eq_left hc]
      exact (augFace_ne_bot_iff _).mpr (J.isRelLowerSet_faces (h ⟨old x.val, hc⟩).property).1⟩
  have extend_apply (h : UpperBase J →o Face J) (s : AugFace J) :
      (extend h) s = if hs : 3 ≤ s.val.card then augmentFace J (h ⟨s, hs⟩) else ⊥ := rfl
  have liftMono {a b : UpperBase J →o Face J} (h : a ≤ b) :
      (liftRow a).hom ≤ (liftRow b).hom := by
    intro x
    change (extend a) x ≤ (extend b) x
    rw [extend_apply, extend_apply]
    by_cases hx : 3 ≤ x.val.card
    · rw [dite_eq_left hx, dite_eq_left hx]
      exact (augmentFace J).monotone (h _)
    · rw [dite_eq_right hx, dite_eq_right hx]
  have start : (liftRow (upperBaseInclusion J)).hom ≤ (identityRow U).hom := by
    intro x
    change (extend (upperBaseInclusion J)) x ≤ x
    rw [extend_apply]
    by_cases hx : 3 ≤ x.val.card
    · rw [dite_eq_left hx]
      exact le_rfl
    · rw [dite_eq_right hx]
      exact bot_le
  have mapFence {a b : UpperBase J →o Face J} (h : EqvGen (· ≤ ·) a b) :
      EqvGen (fun a b : LabelRow U => a.hom ≤ b.hom) (liftRow a) (liftRow b) := by
    induction h with
    | rel a b h => exact .rel _ _ (liftMono h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  have small (a b : AugFace J) (ha : (liftRow f).hom a ≠ ⊥)
      (hab : (liftRow f).hom a ≤ (liftRow f).hom b) : (liftRow f).hom a = (liftRow f).hom b := by
    change (extend f) a ≠ ⊥ at ha
    change (extend f) a ≤ (extend f) b at hab
    change (extend f) a = (extend f) b
    by_cases hia : 3 ≤ a.val.card
    · by_cases hib : 3 ≤ b.val.card
      · rw [extend_apply, dite_eq_left hia, extend_apply, dite_eq_left hib] at hab ⊢
        apply Subtype.ext
        change (f ⟨a, hia⟩).val = (f ⟨b, hib⟩).val
        exact Finset.eq_of_subset_of_card_le hab (by rw [single, single])
      · have he : (extend f) b = ⊥ := by rw [extend_apply, dite_eq_right hib]
        exact (ha (le_bot_iff.mp (he ▸ hab))).elim
    · exact (ha (by rw [extend_apply, dite_eq_right hia])).elim
  have upper : Categorical U :=
    categorical_of_label_fence rank (augRank_strict J) (Fintype.card V)
      (fun s => Finset.card_le_univ s.val) (liftRow f)
      (.trans _ _ _ (.symm _ _ (.rel _ _ start)) (mapFence hf)) small
  exact depth_five_cover_of_upper_categorical fresh upper

#print axioms supported_selector_contracts
#print axioms supported_second_selector_contracts
#print axioms iterated_parameter_selector_contracts

end

run_cmd do
  for name in [``supported_selector_contracts, ``supported_vertex_selector_contracts,
      ``supported_second_selector_contracts, ``parameter_selector_contracts,
      ``iterated_parameter_selector_contracts, ``depth_five_cover_of_height_two_factors,
      ``two_cover_of_upper_base_fence_depth_five] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"


end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSelectorContraction
