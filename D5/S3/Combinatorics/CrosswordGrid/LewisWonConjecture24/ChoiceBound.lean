/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/ChoiceBound
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound the number of special assignments by ranked capacities. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open scoped BigOperators Nat
open D5.S3.Combinatorics.CrosswordRookCounts

open private mem_ordinaryCols from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open private card_intersectionEdges unmatched_across_rook rookCount_le_floored_degree_product from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PlacementUpper

open private leftOrdinaryCols_mono rightOrdinaryCols_anti card_nested_choices_delete_endpoints from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackGeometry

open private mem_transposeGrid transpose_ordinaryRow transpose_ordinaryCol from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackColumn

open private acrossLine_special mem_acrossWordCols_iff transpose_sameAcross transpose_sameDown singleRowAt_col_mono singleWord_disjoint singleWord_ordinary from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
variable {n : ℕ} {W : Finset (Cell n)}

set_option maxHeartbeats 800000 in
private theorem two_nested_count {C α β ε : Type*} [Fintype C] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε] {a : ℕ}
    (L R : Fin a ↪ α) (hd : Disjoint (Set.range L) (Set.range R))
    (A : α → Finset β) (hL : Monotone (A ∘ L)) (hR : Monotone (A ∘ R))
    (endpoint : ε → α) (E : Finset ε) (U : Finset α)
    (hU : ∀ w, w ∈ U ↔ w ∉ E.image endpoint)
    (floor : ℝ) (hf : 0 ≤ floor) (cap : α → ℝ)
    (hcL : ∀ i, cap (L i) = max floor (((A (L i)).card : ℝ) - i.val))
    (hcR : ∀ i, cap (R i) = max floor (((A (R i)).card : ℝ) - i.val))
    (hcO : ∀ w, w ∉ Set.range L → w ∉ Set.range R → (A w).card ≤ cap w)
    (pick : C → (w : ↥U) → ↥(A w))
    (hinj : Function.Injective pick)
    (hdist : ∀ x, Function.Injective fun w => (pick x w).val) :
    (Fintype.card C : ℝ) ≤ ∏ w ∈ U, (cap w + E.card) := by
  classical
  let kept (f : Fin a ↪ α) := Finset.univ.filter fun i => f i ∉ E.image endpoint
  let retain (f : Fin a ↪ α) := (kept f).orderEmbOfFin rfl
  let rest := U \ ((kept L).map L ∪ (kept R).map R)
  let index (f : Fin a ↪ α) (i : Fin (kept f).card) : ↥U :=
    ⟨f (retain f i), (hU _).mpr (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl i)).2⟩
  let restrict (f : Fin a ↪ α) (x : C) : Choices ((A ∘ f) ∘ retain f) :=
    ⟨⟨fun i => (pick x (index f i)).val, fun i j he =>
      (retain f).injective (f.injective (congrArg Subtype.val (hdist x he)))⟩,
      fun i => (pick x (index f i)).property⟩
  let encode (x : C) : Choices ((A ∘ L) ∘ retain L) ×
      Choices ((A ∘ R) ∘ retain R) × ((w : ↥rest) → ↥(A w)) :=
    ⟨restrict L x, restrict R x, fun w =>
      pick x ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩⟩
  have side_mem (f : Fin a ↪ α) : (kept f).map f ⊆ U := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
    exact (hU _).mpr (Finset.mem_filter.mp hi).2
  have hencode : Function.Injective encode := by
    intro x y he
    apply hinj
    funext w
    by_cases hleft : w.val ∈ (kept L).map L
    · obtain ⟨i, hi, hiw⟩ := Finset.mem_map.mp hleft
      have hi' : i ∈ Set.range (retain L) := by
        change i ∈ Set.range ((kept L).orderEmbOfFin rfl)
        rw [Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨j, hj⟩ := hi'
      have eq : index L j = w := Subtype.ext (congrArg L hj |>.trans hiw)
      apply Subtype.ext
      have hv := congrArg (fun z => z.1.val j) he
      change (pick x (index L j)).val = (pick y (index L j)).val at hv
      exact eq ▸ hv
    by_cases hright : w.val ∈ (kept R).map R
    · obtain ⟨i, hi, hiw⟩ := Finset.mem_map.mp hright
      have hi' : i ∈ Set.range (retain R) := by
        change i ∈ Set.range ((kept R).orderEmbOfFin rfl)
        rw [Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨j, hj⟩ := hi'
      have eq : index R j = w := Subtype.ext (congrArg R hj |>.trans hiw)
      apply Subtype.ext
      have hv := congrArg (fun z => z.2.1.val j) he
      change (pick x (index R j)).val = (pick y (index R j)).val at hv
      exact eq ▸ hv
    · let w' : ↥rest := ⟨w.val, Finset.mem_sdiff.mpr
        ⟨w.property, fun h => (Finset.mem_union.mp h).elim hleft hright⟩⟩
      exact congrArg (fun z => z.2.2 w') he
  have hdis : Disjoint ((kept L).map L) ((kept R).map R) := by
    rw [Finset.disjoint_left]
    intro w hl hr
    have hdw : w ∈ Set.range L → w ∉ Set.range R := fun hL hR => Set.disjoint_left.mp hd hL hR
    apply hdw
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hl
      exact ⟨i, hi⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hr
      exact ⟨i, hi⟩
  have hS (f : Fin a ↪ α) (hm : Monotone (A ∘ f))
      (hc : ∀ i, cap (f i) = max floor (((A (f i)).card : ℝ) - i.val)) :
      (Fintype.card (Choices ((A ∘ f) ∘ retain f)) : ℝ) ≤
        ∏ w ∈ (kept f).map f, (cap w + E.card) := by
    rw [Finset.prod_map]
    simpa only [hc, Function.comp_apply] using
      card_nested_choices_delete_endpoints (A ∘ f) hm f endpoint E floor hf
  have hrest : (∏ w : ↥rest, ((A w).card : ℝ)) ≤ ∏ w ∈ rest, (cap w + E.card) := by
    rw [← Finset.prod_attach (f := fun w => (cap w + E.card))]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro w _
    have hmem (f : Fin a ↪ α) (hr : w.val ∈ Set.range f) :
        w.val ∈ (kept f).map f := by
      obtain ⟨i, hi⟩ := hr
      refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
      rw [hi]
      exact (hU _).mp (Finset.mem_sdiff.mp w.property).1
    have hw := (Finset.mem_sdiff.mp w.property).2
    exact (hcO _ (fun h => hw (Finset.mem_union_left _ (hmem L h)))
      (fun h => hw (Finset.mem_union_right _ (hmem R h)))).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hcard := Fintype.card_le_of_injective encode hencode
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi] at hcard
  simp only [Fintype.card_coe] at hcard
  have hreal : (Fintype.card C : ℝ) ≤
      (Fintype.card (Choices ((A ∘ L) ∘ retain L)) : ℝ) *
        ((Fintype.card (Choices ((A ∘ R) ∘ retain R)) : ℝ) *
          ∏ w : ↥rest, ((A w).card : ℝ)) := by exact_mod_cast hcard
  have hsubset := Finset.union_subset (side_mem L) (side_mem R)
  rw [← Finset.prod_sdiff hsubset, Finset.prod_union hdis]
  have hLC := hS L hL hcL
  have hRC := hS R hR hcR
  refine hreal.trans ?_
  rw [mul_comm (∏ x ∈ U \ ((kept L).map L ∪ (kept R).map R), _), mul_assoc]
  exact mul_le_mul hLC (mul_le_mul hRC hrest
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hRC))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
    ((Nat.cast_nonneg _).trans hLC)

/-- The right-word family uses reverse ranks so that its eligible sets increase. -/
noncomputable def rightWordRanked (W : Finset (Cell n)) : Fin (singleRows W).card ↪ AcrossWords W :=
  Fin.revPerm.toEmbedding.trans (singleWord W true)

noncomputable def acrossCapacity (W : Finset (Cell n)) (w : AcrossWords W) : ℝ :=
  max ((n : ℝ) / 16) (((acrossOrdinary w).card : ℝ) -
    if h : ∃ i, singleWord W false i = w then (Classical.choose h).val
    else if h : ∃ i, rightWordRanked W i = w then (Classical.choose h).val
    else 0)

private theorem acrossCapacity_floor (w : AcrossWords W) : (n : ℝ) / 16 ≤ acrossCapacity W w :=
  le_max_left _ _

private theorem ranked_disjoint (W : Finset (Cell n)) :
    Disjoint (Set.range (singleWord W false)) (Set.range (rightWordRanked W)) :=
  (singleWord_disjoint W).mono_right (by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.rev, rfl⟩)

private theorem acrossCapacity_left (i : Fin (singleRows W).card) :
    acrossCapacity W (singleWord W false i) =
      max ((n : ℝ) / 16) (((acrossOrdinary (singleWord W false i)).card : ℝ) - i.val) := by
  have h : ∃ j, singleWord W false j = singleWord W false i := ⟨i, rfl⟩
  rw [acrossCapacity, dite_eq_left h, (singleWord W false).injective (Classical.choose_spec h)]

private theorem acrossCapacity_right (i : Fin (singleRows W).card) :
    acrossCapacity W (rightWordRanked W i) =
      max ((n : ℝ) / 16) (((acrossOrdinary (rightWordRanked W i)).card : ℝ) - i.val) := by
  have h : ∃ j, rightWordRanked W j = rightWordRanked W i := ⟨i, rfl⟩
  rw [acrossCapacity, dite_eq_right (show ¬ (∃ j, singleWord W false j = rightWordRanked W i) from
      fun hL => Set.disjoint_left.mp (ranked_disjoint W) hL h),
    dite_eq_left h, (rightWordRanked W).injective (Classical.choose_spec h)]

private theorem acrossCapacity_other (w : AcrossWords W)
    (hl : w ∉ Set.range (singleWord W false)) (hr : w ∉ Set.range (rightWordRanked W)) :
    acrossCapacity W w = max ((n : ℝ) / 16) (acrossOrdinary w).card := by
  rw [acrossCapacity, dite_eq_right (show ¬ (∃ i, singleWord W false i = w) from hl),
    dite_eq_right (show ¬ (∃ i, rightWordRanked W i = w) from hr), Nat.cast_zero, sub_zero]

private theorem exists_acrossPick {E : SpecialMatchings W} (X : AcrossChoices E)
    (w : ↥(Finset.univ \ (intersectionEdges E).image acrossEndpoint)) : ∃ j : ↥(acrossOrdinary w.val), (acrossLine w.val, j.val) ∈ X.val := by
  classical
  have h (c : AcrossCells W) (hc : Quotient.mk (acrossWordSetoid W) c = w.val) :=
    unmatched_across_rook X c (fun hm => (Finset.mem_sdiff.mp w.property).2 (hc ▸ hm))
  obtain ⟨c, hc⟩ := Quotient.exists_rep w.val
  let d := Classical.choose (h c hc)
  have hd := Classical.choose_spec (h c hc)
  have hdword : Quotient.mk (acrossWordSetoid W)
      ⟨d, X.property.white hd.1, (X.property.lines _ hd.1).1⟩ = w.val :=
    (Quotient.sound hd.2).symm.trans hc
  have hm : d.2 ∈ acrossWordCols w.val := by
    simp only [acrossWordCols, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨d, X.property.white hd.1, (X.property.lines _ hd.1).1⟩, hdword, rfl⟩
  refine ⟨⟨d.2, Finset.mem_inter.mpr
    ⟨hm, (mem_ordinaryCols _).mpr (X.property.lines _ hd.1).2⟩⟩, ?_⟩
  have hrow := congrArg acrossLine hdword
  change d.1 = acrossLine w.val at hrow
  rw [← hrow]
  exact hd.1

private noncomputable def acrossPick {E : SpecialMatchings W} (X : AcrossChoices E)
    (w : ↥(Finset.univ \ (intersectionEdges E).image acrossEndpoint)) : ↥(acrossOrdinary w.val) :=
  Classical.choose (exists_acrossPick X w)

private theorem acrossPick_mem {E : SpecialMatchings W} (X : AcrossChoices E)
    (w : ↥(Finset.univ \ (intersectionEdges E).image acrossEndpoint)) :
    (acrossLine w.val, (acrossPick X w).val) ∈ X.val :=
  Classical.choose_spec (exists_acrossPick X w)

private theorem acrossPick_word {E : SpecialMatchings W} (X : AcrossChoices E)
    (w : ↥(Finset.univ \ (intersectionEdges E).image acrossEndpoint)) :
    Quotient.mk (acrossWordSetoid W)
      ⟨(acrossLine w.val, (acrossPick X w).val), X.property.white (acrossPick_mem X w),
        acrossLine_special w.val⟩ = w.val :=
  ((mem_acrossWordCols_iff _ _).mp (Finset.mem_inter.mp (acrossPick X w).property).1).choose_spec

private theorem acrossPick_injective {E : SpecialMatchings W} :
    Function.Injective (acrossPick (E := E)) := by
  classical
  intro X Y h
  apply Subtype.ext
  ext d
  suffices H : ∀ (F G : AcrossChoices E), acrossPick F = acrossPick G → d ∈ F.val → d ∈ G.val
    from ⟨H X Y h, H Y X h.symm⟩
  intro F G hFG hd
  let c : AcrossCells W := ⟨d, F.property.white hd, (F.property.lines _ hd).1⟩
  let w : ↥(Finset.univ \ (intersectionEdges E).image acrossEndpoint) :=
    ⟨Quotient.mk _ c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro hm
      obtain ⟨e, he, hword⟩ := Finset.mem_image.mp hm
      have he' := Finset.mem_subtype.mp he
      exact F.property.nonattacking _ (Finset.mem_union_left _ he')
        _ (Finset.mem_union_right _ hd)
        (fun eq => e.property.2.2 (eq ▸ (F.property.lines _ hd).2))
        (Quotient.exact hword)⟩⟩
  have hp := acrossPick_mem F w
  have heq : (acrossLine w.val, (acrossPick F w).val) = d := by
    by_contra hn
    exact F.property.nonattacking _ (Finset.mem_union_right _ hp)
      _ (Finset.mem_union_right _ hd) hn (Quotient.exact (acrossPick_word F w))
  rw [← heq, congrFun hFG w]
  exact acrossPick_mem G w

private theorem acrossPick_distinct {E : SpecialMatchings W} (X : AcrossChoices E) :
    Function.Injective fun w => (acrossPick X w).val := by
  intro w v h
  have he := X.property.injectiveCol _ (acrossPick_mem X w) _ (acrossPick_mem X v) h
  apply Subtype.ext
  exact (acrossPick_word X w).symm.trans ((congrArg (Quotient.mk (acrossWordSetoid W))
    (Subtype.ext he)).trans (acrossPick_word X v))

private theorem card_acrossChoices_le_capacity (E : SpecialMatchings W) :
    (Fintype.card (AcrossChoices E) : ℝ) ≤
      unmatchedProduct acrossEndpoint (fun w => acrossCapacity W w + E.val.card)
        (intersectionEdges E) := by
  classical
  have hL : Monotone (acrossOrdinary ∘ singleWord W false) := by
    intro i j h
    simpa only [Function.comp_apply, singleWord_ordinary, Bool.false_eq_true, ite_false] using
      leftOrdinaryCols_mono W (singleRowAt_col_mono W h)
  have hR : Monotone (acrossOrdinary ∘ rightWordRanked W) := by
    intro i j h
    change acrossOrdinary (singleWord W true i.rev) ⊆ acrossOrdinary (singleWord W true j.rev)
    simpa only [singleWord_ordinary, ite_true] using
      rightOrdinaryCols_anti W (singleRowAt_col_mono W (Fin.rev_le_rev.mpr h))
  unfold unmatchedProduct
  rw [← card_intersectionEdges E]
  exact two_nested_count _ _ (ranked_disjoint W) _ hL hR acrossEndpoint _ _ (by simp) _
    (by positivity) _ acrossCapacity_left acrossCapacity_right
    (fun w hl hr => (acrossCapacity_other w hl hr).symm ▸ le_max_right _ _)
    acrossPick acrossPick_injective acrossPick_distinct

private theorem mem_swap_grid {S : Finset (Cell n)} {c : Cell n} :
    c.swap ∈ transposeGrid S ↔ c ∈ S := by
  rcases c with ⟨i,j⟩
  exact mem_transposeGrid

private def matchTranspose (E : SpecialMatchings W) : SpecialMatchings (transposeGrid W) :=
  ⟨transposeGrid E.val, by
    constructor
    · intro c hc
      exact (mem_swap_grid (c := c.swap)).mpr (E.property.white
        ((mem_swap_grid (c := c.swap)).mp hc))
    · intro c hc d hd hne
      have hne' : c.swap ≠ d.swap := fun h => hne (by simpa using congrArg Prod.swap h)
      have h := E.property.nonattacking c.swap ((mem_swap_grid (c := c.swap)).mp hc)
        d.swap ((mem_swap_grid (c := d.swap)).mp hd) hne'
      refine ⟨fun ha => h.2 ?_, fun hv => h.1 ?_⟩
      · exact (transpose_sameAcross W c.swap d.swap).mp (by simpa using ha)
      · exact (transpose_sameDown W c.swap d.swap).mp (by simpa using hv)
    · intro c hc
      have h := E.property.special c.swap ((mem_swap_grid (c := c.swap)).mp hc)
      simpa using And.intro h.2 h.1⟩

private def choiceTranspose {E : SpecialMatchings W} (Y : DownChoices E) :
    AcrossChoices (matchTranspose E) :=
  ⟨transposeGrid Y.val, by
    have hu (c : Cell n) : c ∈ transposeGrid E.val ∪ transposeGrid Y.val ↔
        c.swap ∈ E.val ∪ Y.val := by
      simp only [Finset.mem_union]
      exact or_congr (mem_swap_grid (c := c.swap)) (mem_swap_grid (c := c.swap))
    constructor
    · intro c hc
      exact (mem_swap_grid (c := c.swap)).mpr (Y.property.white
        ((mem_swap_grid (c := c.swap)).mp hc))
    · intro c hc
      have h := Y.property.lines c.swap ((mem_swap_grid (c := c.swap)).mp hc)
      simpa using And.intro h.2 h.1
    · intro c hc d hd he
      have h := Y.property.injectiveRow c.swap ((mem_swap_grid (c := c.swap)).mp hc)
        d.swap ((mem_swap_grid (c := d.swap)).mp hd) he
      simpa using congrArg Prod.swap h
    · intro c hc d hd hne
      have hne' : c.swap ≠ d.swap := fun h => hne (by simpa using congrArg Prod.swap h)
      have h := Y.property.nonattacking c.swap ((hu c).mp hc) d.swap ((hu d).mp hd) hne'
      intro ha
      exact h ((transpose_sameAcross W c.swap d.swap).mp (by simpa using ha))
    · intro c hw hs
      obtain ⟨d, hd, h⟩ := Y.property.covers c.swap ((mem_swap_grid (c := c.swap)).mp hw)
        (fun ho => hs ((transpose_ordinaryRow W c.1).mpr ho))
      exact ⟨d.swap, (hu _).mpr hd, by simpa only [Prod.swap_swap] using (transpose_sameAcross W c.swap d).mpr h⟩⟩

noncomputable def downCapacity (W : Finset (Cell n)) (w : DownWords W) : ℝ :=
  acrossCapacity (transposeGrid W) (downWordTranspose W w)

private theorem mem_transpose_matched (E : SpecialMatchings W) (w : DownWords W) :
    downWordTranspose W w ∈ (intersectionEdges (matchTranspose E)).image acrossEndpoint ↔
      w ∈ (intersectionEdges E).image downEndpoint := by
  classical
  constructor
  · intro hm
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
    let d : IntersectionCells W := ⟨c.val.swap, by
      exact ⟨(mem_swap_grid (c := c.val.swap)).mp c.property.1,
        fun ho => c.property.2.2 ((transpose_ordinaryCol W c.val.2).mpr ho),
        fun ho => c.property.2.1 ((transpose_ordinaryRow W c.val.1).mpr ho)⟩⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_subtype.mpr ?_, (downWordTranspose W).injective ?_⟩
    · exact (mem_swap_grid (c := d.val)).mp (Finset.mem_subtype.mp hc)
    · exact he
  · intro hm
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
    let d : IntersectionCells (transposeGrid W) := ⟨c.val.swap, by
      exact ⟨mem_swap_grid.mpr c.property.1,
        fun ho => c.property.2.2 ((transpose_ordinaryRow W c.val.2).mp ho),
        fun ho => c.property.2.1 ((transpose_ordinaryCol W c.val.1).mp ho)⟩⟩
    exact Finset.mem_image.mpr ⟨d, Finset.mem_subtype.mpr (mem_swap_grid.mpr
      (Finset.mem_subtype.mp hc)), rfl⟩

private theorem card_downChoices_le_capacity (E : SpecialMatchings W) :
    (Fintype.card (DownChoices E) : ℝ) ≤
      unmatchedProduct downEndpoint (fun w => downCapacity W w + E.val.card)
        (intersectionEdges E) := by
  classical
  have hi : Function.Injective (choiceTranspose (E := E)) := by
    intro X Y h
    apply Subtype.ext
    have he := congrArg (fun z : AcrossChoices (matchTranspose E) => transposeGrid z.val) h
    simpa [choiceTranspose] using he
  have h := (show (Fintype.card (DownChoices E) : ℝ) ≤
      Fintype.card (AcrossChoices (matchTranspose E)) by
    exact_mod_cast Fintype.card_le_of_injective _ hi).trans
    (card_acrossChoices_le_capacity (matchTranspose E))
  refine h.trans_eq ?_
  unfold unmatchedProduct downCapacity
  have hc : (matchTranspose E).val.card = E.val.card := Finset.card_map _
  rw [hc]
  symm
  apply Finset.prod_bijective (downWordTranspose W) (downWordTranspose W).bijective
  · intro w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_transpose_matched]
  · intros
    rfl

/-- The partial-matching product with both global ordinary-line counts discharged. -/
private theorem rookCount_le_ranked_degree_product (W : Finset (Cell n)) (m k : ℕ)
    (hn : 0 < n)
    (hrow : (ordinaryRows W).card = m + Fintype.card (DownWords W))
    (hcol : (ordinaryCols W).card = m + Fintype.card (AcrossWords W))
    (hA : Fintype.card (AcrossWords W) ≤ 2 * k)
    (hD : Fintype.card (DownWords W) ≤ 2 * k) :
    let Q := (n : ℝ) * Real.exp (64 * k / n)
    (rookCount W : ℝ) ≤
      (m ! : ℝ) *
        (∏ w, Real.sqrt (acrossCapacity W w ^ 2 + Q * intersectionDegree Finset.univ acrossEndpoint w)) *
        (∏ w, Real.sqrt (downCapacity W w ^ 2 + Q * intersectionDegree Finset.univ downEndpoint w)) :=
  rookCount_le_floored_degree_product W m k (acrossCapacity W) (downCapacity W)
    hn hrow hcol hA hD acrossCapacity_floor (fun _ => acrossCapacity_floor _)
    card_acrossChoices_le_capacity card_downChoices_le_capacity

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
