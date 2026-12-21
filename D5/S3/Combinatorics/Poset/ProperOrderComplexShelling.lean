/- GID: D5/S3/Combinatorics/Poset/ProperOrderComplexShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/ProperOrderComplexShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rooted recursive atom ordering shells the proper order complex of a finite graded poset. -/
import D5.S3.Combinatorics.Poset.RecursiveAtomOrdering
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Shellability of the proper part of a finite ranked poset

Deleting the two endpoints identifies the saturated paths with the facets
of the order complex. Lexicographic order on the rooted cover positions
then satisfies the pairwise facet shelling criterion.
-/

set_option autoImplicit false

noncomputable section

namespace RecursiveAtomShelling

open IntervalCoverPaths

variable {α : Type*} [PartialOrder α] [BoundedOrder α]

/-- An enumeration of all facets satisfying the pure shelling exchange criterion. -/
def FacetShelling {V : Type*} [DecidableEq V] (faces : Set (Finset V)) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (facets : Fin m ≃ {F : Finset V // Maximal (· ∈ faces) F}),
    0 < m ∧ (∀ i, (facets i).val.card = r) ∧
    ∀ ⦃i j : Fin m⦄, i < j →
      ∃ l < j, ∃ w ∈ (facets j).val \ (facets i).val,
        (facets j).val \ (facets l).val = {w}

/-- Nonempty chains of the proper part of a bounded poset. -/
def properOrderComplex (α : Type*) [PartialOrder α] [BoundedOrder α] :
    PreAbstractSimplicialComplex α where
  faces := {F | F.Nonempty ∧ IsChain (· ≤ ·) (↑F : Set α) ∧
    ∀ v ∈ F, ⊥ < v ∧ v < ⊤}
  isRelLowerSet_faces := by
    rintro F ⟨hF, hc, hv⟩
    exact ⟨hF, fun G hGF hG => ⟨hG, hc.mono hGF, fun v h => hv v (hGF h)⟩⟩

variable [Finite α] [DecidableEq α]

private def verticesFinset {x y : α} (C : SaturatedChain x y) : Finset α :=
  (Set.toFinite (chainVertices C)).toFinset

omit [BoundedOrder α] [DecidableEq α] in
@[simp]
private theorem mem_verticesFinset {x y w : α} {C : SaturatedChain x y} :
    w ∈ verticesFinset C ↔ w ∈ chainVertices C := Set.Finite.mem_toFinset _

omit [BoundedOrder α] in
private theorem verticesFinset_card {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    {x y : α} (C : SaturatedChain x y) :
    (verticesFinset C).card = rank y + 1 - rank x := by
  induction C with
  | nil x =>
    have he : verticesFinset (SaturatedChain.nil x) = {x} := by
      ext v
      simp
    rw [he, Finset.card_singleton]
    omega
  | @cons x a y hx C ih =>
    have he : verticesFinset (.cons hx C) = insert x (verticesFinset C) := by
      ext v
      simp
    have hn : x ∉ verticesFinset C := fun h =>
      hx.lt.not_ge ((chainVertices_maximal C).1 (mem_verticesFinset.mp h)).1
    rw [he, Finset.card_insert_of_notMem hn, ih]
    have hstep := step hx
    have hle := (rank_strictMono step).monotone C.le
    omega

/-- The vertices on a saturated bottom-to-top path other than its endpoints. -/
private def properVertices (C : SaturatedChain (⊥ : α) ⊤) : Finset α :=
  ((verticesFinset C).erase ⊥).erase ⊤

private theorem mem_properVertices {v : α} {C : SaturatedChain (⊥ : α) ⊤} :
    v ∈ properVertices C ↔ v ∈ chainVertices C ∧ ⊥ < v ∧ v < ⊤ := by
  simp only [properVertices, Finset.mem_erase, mem_verticesFinset, lt_iff_le_and_ne, bot_le,
    le_top, true_and]
  constructor
  · rintro ⟨ht, hb, hv⟩
    exact ⟨hv, Ne.symm hb, ht⟩
  · rintro ⟨hv, hb, ht⟩
    exact ⟨ht, Ne.symm hb, hv⟩

omit [Finite α] [DecidableEq α] in
private theorem endpoints_mem (C : SaturatedChain (⊥ : α) ⊤) :
    (⊥ : α) ∈ chainVertices C ∧ (⊤ : α) ∈ chainVertices C := by
  exact ⟨left_mem_chainVertices C, right_mem_chainVertices C⟩

private theorem properVertices_card {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (height : rank ⊥ + 2 ≤ rank ⊤) (C : SaturatedChain (⊥ : α) ⊤) :
    (properVertices C).card = rank ⊤ - rank ⊥ - 1 := by
  have hne : (⊤ : α) ≠ ⊥ := fun h => by
    rw [h] at height
    omega
  have hm := endpoints_mem C
  have hbot : (⊥ : α) ∈ verticesFinset C := mem_verticesFinset.mpr hm.1
  have htop : (⊤ : α) ∈ (verticesFinset C).erase ⊥ :=
    Finset.mem_erase.mpr ⟨hne, mem_verticesFinset.mpr hm.2⟩
  rw [properVertices, Finset.card_erase_of_mem htop, Finset.card_erase_of_mem hbot,
    verticesFinset_card step]
  omega

private theorem properVertices_face {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (height : rank ⊥ + 2 ≤ rank ⊤) (C : SaturatedChain (⊥ : α) ⊤) :
    properVertices C ∈ (properOrderComplex α).faces := by
  refine ⟨Finset.card_pos.mp ?_, (chainVertices_maximal C).2.1.mono ?_, ?_⟩
  · rw [properVertices_card step height]
    omega
  · exact fun _ hv => (mem_properVertices.mp hv).1
  · exact fun _ hv => (mem_properVertices.mp hv).2

private theorem exists_containing_path {F : Finset α} (hF : F ∈ (properOrderComplex α).faces) :
    ∃ C : SaturatedChain (⊥ : α) ⊤, F ⊆ properVertices C := by
  obtain ⟨s, hs, hsub⟩ := hF.2.1.exists_maxChain
  have hm : IsIntervalMaxChain (⊥ : α) ⊤ s :=
    ⟨fun _ _ => ⟨bot_le, le_top⟩, hs.1, fun {_} _ hchain hst => (hs.2 hchain hst).ge⟩
  obtain ⟨C, hC, _⟩ := (intervalMaxChain_iff bot_le s).mp hm
  exact ⟨C, fun v hv => mem_properVertices.mpr
    ⟨hC.symm ▸ hsub (show v ∈ (↑F : Set α) from hv), hF.2.2 v hv⟩⟩

private theorem properVertices_injective :
    Function.Injective (properVertices (α := α)) := by
  intro C D h
  obtain ⟨E, _, hu⟩ := (intervalMaxChain_iff bot_le (chainVertices C)).mp
    (chainVertices_maximal C)
  refine (hu C rfl).trans (hu D ?_).symm
  change chainVertices D = chainVertices C
  symm
  ext v
  by_cases hb : v = ⊥
  · subst v
    exact iff_of_true (endpoints_mem C).1 (endpoints_mem D).1
  by_cases ht : v = ⊤
  · subst v
    exact iff_of_true (endpoints_mem C).2 (endpoints_mem D).2
  have hp : ⊥ < v ∧ v < ⊤ :=
    ⟨lt_of_le_of_ne bot_le (Ne.symm hb), lt_of_le_of_ne le_top ht⟩
  simpa only [mem_properVertices, hp.1, hp.2, and_true] using
    (Finset.ext_iff.mp h v)

/-- Saturated paths correspond to the facets of the proper-part order complex. -/
private def properFacetEquiv {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (height : rank ⊥ + 2 ≤ rank ⊤) :
    SaturatedChain (⊥ : α) ⊤ ≃
      {F : Finset α // Maximal (· ∈ (properOrderComplex α).faces) F} := by
  let facet (C : SaturatedChain (⊥ : α) ⊤) :
      {F : Finset α // Maximal (· ∈ (properOrderComplex α).faces) F} :=
    ⟨properVertices C, properVertices_face step height C, by
      intro F hF hCF
      obtain ⟨D, hFD⟩ := exists_containing_path hF
      have hcard := (properVertices_card step height D).trans
        (properVertices_card step height C).symm
      have he := Finset.eq_of_subset_of_card_le (hCF.trans hFD) hcard.le
      rw [← he] at hFD
      exact hFD⟩
  refine Equiv.ofBijective facet ⟨?_, ?_⟩
  · exact fun _ _ h => properVertices_injective (congrArg Subtype.val h)
  · intro F
    obtain ⟨C, hC⟩ := exists_containing_path F.property.1
    exact ⟨C, Subtype.ext (Finset.Subset.antisymm
      ((F.property.2 (properVertices_face step height C)) hC) hC)⟩

@[simp]
private theorem properFacetEquiv_val {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (height : rank ⊥ + 2 ≤ rank ⊤) (C : SaturatedChain (⊥ : α) ⊤) :
    (properFacetEquiv step height C).val = properVertices C := rfl

private theorem properVertices_pairwise {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (order : CoverOrder α) (rao : IsRAOFrom order [] (⊥ : α))
    (C D : SaturatedChain (⊥ : α) ⊤) (hCD : pathCode order [] C < pathCode order [] D) :
    ∃ E : SaturatedChain (⊥ : α) ⊤, pathCode order [] E < pathCode order [] D ∧
      ∃ w ∈ properVertices D \ properVertices C,
        properVertices D \ properVertices E = {w} := by
  obtain ⟨E, hE, w, hwD, hwC, hdiff⟩ := pairwise_path_shelling step order [] rao C D hCD
  have hproper : ⊥ < w ∧ w < ⊤ :=
    ⟨lt_of_le_of_ne bot_le (fun h => hwC (h ▸ (endpoints_mem C).1)),
     lt_of_le_of_ne le_top (fun h => hwC (h.symm ▸ (endpoints_mem C).2))⟩
  refine ⟨E, hE, w, Finset.mem_sdiff.mpr
    ⟨mem_properVertices.mpr ⟨hwD, hproper⟩, fun h => hwC (mem_properVertices.mp h).1⟩, ?_⟩
  ext v
  have he := Set.ext_iff.mp hdiff v
  simp only [Set.mem_sdiff, Set.mem_singleton_iff] at he
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_properVertices]
  constructor
  · rintro ⟨⟨hvD, hv⟩, hn⟩
    exact he.mp ⟨hvD, fun hvE => hn ⟨hvE, hv⟩⟩
  · rintro rfl
    exact ⟨⟨hwD, hproper⟩, fun h => (he.mpr rfl).2 h.1⟩

/-- Wachs's recursive atom-ordering conditions imply a pure shelling of the
proper-part order complex of a finite ranked poset. -/
theorem properOrderComplex_shelling_of_rao {rank : α → ℕ}
    (step : ∀ {x y : α}, x ⋖ y → rank y = rank x + 1)
    (height : rank ⊥ + 2 ≤ rank ⊤)
    (order : CoverOrder α) (rao : IsRAOFrom order [] (⊥ : α)) :
    FacetShelling (properOrderComplex α).faces (rank ⊤ - rank ⊥ - 1) := by
  let : Fintype α := Fintype.ofFinite α
  let P := SaturatedChain (⊥ : α) ⊤
  let : Finite P := Finite.of_injective (properVertices (α := α)) properVertices_injective
  let : Fintype P := Fintype.ofFinite P
  let : LinearOrder P := LinearOrder.lift' (pathCode order []) (pathCode_injective order [])
  let e : Fin (Fintype.card P) ≃o P := Fintype.orderIsoFinOfCardEq P rfl
  let facets := e.toEquiv.trans (properFacetEquiv step height)
  refine ⟨Fintype.card P, facets, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr (nonempty_saturatedChain bot_le)
  · intro i
    change (properFacetEquiv step height (e i)).val.card = _
    rw [properFacetEquiv_val, properVertices_card step height]
  · intro i j hij
    have hcodes : pathCode order [] (e i) < pathCode order [] (e j) := e.strictMono hij
    obtain ⟨E, hE, w, hw, hdiff⟩ := properVertices_pairwise step order rao (e i) (e j) hcodes
    have hlt : e.symm E < j := e.symm_apply_lt.mpr hE
    have he : (facets (e.symm E)).val = properVertices E := by
      change (properFacetEquiv step height (e (e.symm E))).val = _
      rw [e.apply_symm_apply, properFacetEquiv_val]
    refine ⟨e.symm E, hlt, w, hw, ?_⟩
    rw [he]
    exact hdiff

end RecursiveAtomShelling

noncomputable section

namespace RecursiveAtomShelling

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The nonempty chains using only vertices in the given set. -/
def chainComplex (region : Set α) : PreAbstractSimplicialComplex α where
  faces := {F | F.Nonempty ∧ IsChain (· ≤ ·) (↑F : Set α) ∧ ∀ v ∈ F, v ∈ region}
  isRelLowerSet_faces := by
    rintro F ⟨hF, hc, hv⟩
    exact ⟨hF, fun G hGF hG => ⟨hG, hc.mono hGF, fun v h => hv v (hGF h)⟩⟩

theorem properOrderComplex_eq_chainComplex [BoundedOrder α] :
    properOrderComplex α = chainComplex {v : α | ⊥ < v ∧ v < ⊤} := rfl

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
private theorem chainComplex_map_face (e : α ↪o β) {s : Set α} {t : Set β}
    (he : e '' s = t) (F : Finset α) :
    F.map e.toEmbedding ∈ (chainComplex t).faces ↔ F ∈ (chainComplex s).faces := by
  change ((F.map e.toEmbedding).Nonempty ∧ IsChain (· ≤ ·) (↑(F.map e.toEmbedding) : Set β) ∧
    ∀ v ∈ F.map e.toEmbedding, v ∈ t) ↔
      (F.Nonempty ∧ IsChain (· ≤ ·) (↑F : Set α) ∧ ∀ v ∈ F, v ∈ s)
  rw [← he]
  constructor
  · rintro ⟨hne, hc, hv⟩
    refine ⟨Finset.map_nonempty.mp hne, ?_, ?_⟩
    · intro a ha b hb hab
      have hab' : e a ≠ e b := fun h => hab (e.injective h)
      have h := hc (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb) hab'
      exact h.elim (fun h => Or.inl (e.le_iff_le.mp h)) (fun h => Or.inr (e.le_iff_le.mp h))
    · intro a ha
      obtain ⟨a', ha', heq⟩ := hv (e a) (Finset.mem_map_of_mem _ ha)
      exact e.injective heq ▸ ha'
  · rintro ⟨hne, hc, hv⟩
    refine ⟨Finset.map_nonempty.mpr hne, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact (hc hx hy (fun h => hab (congrArg e h))).elim
        (fun h => Or.inl (e.monotone h)) (fun h => Or.inr (e.monotone h))
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨x, hv x hx, rfl⟩

omit [DecidableEq β] in
private theorem chainComplex_lift_face (e : α ↪o β) {s : Set α} {t : Set β}
    (he : e '' s = t) {G : Finset β} (hG : G ∈ (chainComplex t).faces) :
    ∃ F : Finset α, F.map e.toEmbedding = G := by
  classical
  have hr (v : β) (hv : v ∈ G) : ∃ x : α, e x = v := by
    have ht := hG.2.2 v hv
    rw [← he] at ht
    obtain ⟨x, _, hx⟩ := ht
    exact ⟨x, hx⟩
  let f (v : {v : β // v ∈ G}) := (hr v.val v.property).choose
  have hf (v : {v : β // v ∈ G}) : e (f v) = v.val := (hr v.val v.property).choose_spec
  refine ⟨G.attach.image f, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    change e (f a) ∈ G
    rw [hf]
    exact a.property
  · intro hv
    exact Finset.mem_map.mpr ⟨f ⟨v, hv⟩,
      Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, hf ⟨v, hv⟩⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem chainComplex_map_facet (e : α ↪o β) {s : Set α} {t : Set β}
    (he : e '' s = t) (F : Finset α) :
    Maximal (· ∈ (chainComplex t).faces) (F.map e.toEmbedding) ↔
      Maximal (· ∈ (chainComplex s).faces) F := by
  constructor
  · intro h
    refine ⟨(chainComplex_map_face e he F).mp h.1, fun G hG hFG => ?_⟩
    exact Finset.map_subset_map.mp
      (h.2 ((chainComplex_map_face e he G).mpr hG) (Finset.map_subset_map.mpr hFG))
  · intro h
    refine ⟨(chainComplex_map_face e he F).mpr h.1, fun G hG hFG => ?_⟩
    classical
    obtain ⟨F', rfl⟩ := chainComplex_lift_face e he hG
    exact Finset.map_subset_map.mpr
      (h.2 ((chainComplex_map_face e he F').mp hG) (Finset.map_subset_map.mp hFG))

private def chainComplex_facetEquiv (e : α ↪o β) {s : Set α} {t : Set β}
    (he : e '' s = t) :
    {F : Finset α // Maximal (· ∈ (chainComplex s).faces) F} ≃
      {G : Finset β // Maximal (· ∈ (chainComplex t).faces) G} :=
  Equiv.ofBijective (fun F => ⟨F.val.map e.toEmbedding, (chainComplex_map_facet e he _).mpr F.property⟩)
    ⟨fun _ _ h => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)), by
      intro G
      obtain ⟨F, hF⟩ := chainComplex_lift_face e he G.property.1
      refine ⟨⟨F, (chainComplex_map_facet e he F).mp ?_⟩, Subtype.ext hF⟩
      rw [hF]
      exact G.property⟩

theorem chainComplex_shellable_of_image (e : α ↪o β) {s : Set α} {t : Set β}
    (he : e '' s = t) {r : ℕ}
    (h : FacetShelling (chainComplex t).faces r) :
    FacetShelling (chainComplex s).faces r := by
  obtain ⟨m, faces, hm, hcard, hshell⟩ := h
  let relabel := chainComplex_facetEquiv e he
  let source := faces.trans relabel.symm
  have hmap (i : Fin m) : (source i).val.map e.toEmbedding = (faces i).val :=
    congrArg Subtype.val (relabel.apply_symm_apply (faces i))
  refine ⟨m, source, hm, ?_, ?_⟩
  · intro i
    rw [← Finset.card_map e.toEmbedding, hmap]
    exact hcard i
  · intro i j hij
    obtain ⟨l, hlj, w, hw, hdiff⟩ := hshell hij
    have hw' : w ∈ ((source j).val \ (source i).val).map e.toEmbedding := by
      rwa [Finset.map_sdiff, hmap, hmap]
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw'
    refine ⟨l, hlj, v, hv, Finset.map_injective e.toEmbedding ?_⟩
    rw [Finset.map_sdiff, hmap, hmap, Finset.map_singleton]
    exact hdiff

/-- Pure shellability for the face set with the empty face included. -/
def PureShellableWithEmptyFace (K : PreAbstractSimplicialComplex α) (r : ℕ) : Prop :=
  FacetShelling (insert ∅ K.faces) r

omit [PartialOrder α] in
theorem shellableWithEmptyFace_of_shellable {K : PreAbstractSimplicialComplex α} {r : ℕ}
    (h : FacetShelling K.faces r) : PureShellableWithEmptyFace K r := by
  obtain ⟨m, facets, hm, hc, hs⟩ := h
  have hex : ∃ G ∈ K.faces, G.Nonempty := by
    let G := facets ⟨0, hm⟩
    exact ⟨G.val, G.property.1, (K.isRelLowerSet_faces G.property.1).1⟩
  have hmax (F : Finset α) :
      Maximal (· ∈ K.faces) F ↔ Maximal (· ∈ insert ∅ K.faces) F := by
    constructor
    · intro hF
      refine ⟨Set.mem_insert_of_mem _ hF.1, fun G hG hFG => ?_⟩
      rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact Finset.empty_subset _
      · exact hF.2 hG hFG
    · intro hF
      refine ⟨?_, fun _ hG hFG => hF.2 (Set.mem_insert_of_mem _ hG) hFG⟩
      rcases Set.mem_insert_iff.mp hF.1 with rfl | hF'
      · obtain ⟨G, hG, hn⟩ := hex
        obtain ⟨a, ha⟩ := hn
        exact (Finset.notMem_empty a (hF.2 (Set.mem_insert_of_mem _ hG)
          (Finset.empty_subset _) ha)).elim
      · exact hF'
  let e := Equiv.subtypeEquivRight hmax
  exact ⟨m, facets.trans e, hm, hc, hs⟩

omit [PartialOrder α] in
theorem shellableWithEmptyFace_of_no_nonempty_faces {K : PreAbstractSimplicialComplex α}
    (h : K.faces = ∅) : PureShellableWithEmptyFace K 0 := by
  unfold PureShellableWithEmptyFace FacetShelling
  rw [h]
  have hF (F : Finset α) : Maximal (· ∈ insert ∅ (∅ : Set (Finset α))) F ↔ F = ∅ := by
    have hmem (G : Finset α) : G ∈ insert ∅ (∅ : Set (Finset α)) ↔ G = ∅ := by simp
    constructor
    · exact fun h => (hmem F).mp h.1
    · rintro rfl
      exact ⟨(hmem _).mpr rfl, fun _ hG _ => ((hmem _).mp hG).symm ▸ le_rfl⟩
  let e := Equiv.subtypeEquivRight hF
  let : Unique {F : Finset α // Maximal (· ∈ insert ∅ (∅ : Set (Finset α))) F} :=
    e.unique
  let facets : Fin 1 ≃ {F : Finset α // Maximal (· ∈ insert ∅ (∅ : Set (Finset α))) F} :=
    Equiv.ofUnique _ _
  refine ⟨1, facets, by decide, ?_, ?_⟩
  · intro i
    rw [(hF _).mp (facets i).property, Finset.card_empty]
  · intro i j hij
    exact (ne_of_lt hij (Subsingleton.elim i j)).elim

omit [PartialOrder α] in
theorem no_facet_shelling_of_no_nonempty_faces {K : PreAbstractSimplicialComplex α}
    (h : K.faces = ∅) (r : ℕ) : ¬ FacetShelling K.faces r := by
  rintro ⟨m, facets, hm, _, _⟩
  have impossible (F : Finset α) (hF : F ∈ K.faces) : False := by
    rw [h] at hF
    exact hF
  exact impossible _ (facets ⟨0, hm⟩).property.1

end RecursiveAtomShelling
