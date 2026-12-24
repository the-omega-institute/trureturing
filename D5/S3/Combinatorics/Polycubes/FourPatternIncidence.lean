/- GID: D5/S3/Combinatorics/Polycubes/FourPatternIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourPatternIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify four minimal feasible rows and constrain repeated incidence columns. -/
import D5.S3.Combinatorics.Polycubes.MembershipParityFill
import Mathlib.Combinatorics.SetFamily.LYM

/-! Omega original. Weighted threshold incidence on four occupied mixed groups. -/
set_option autoImplicit false
open Finset
open D5.S3.Combinatorics.Polycubes
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

namespace D5.S3.Combinatorics.Polycubes.FourPatternIncidence

private theorem weighted_posSet {k : ℕ} (w s : Fin k → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    weighted w s = 2 * (∑ i ∈ posSet s, w i) - ∑ i, w i := by
  unfold weighted posSet
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases hs i with hi | hi <;> simp [hi]
  ring

private theorem threshold_posSet {k : ℕ} (w : Fin k → ℤ) (q : ℤ) (S : Finset (Fin k)) :
    S ∈ (thresholdSigns w q).image posSet ↔ q ≤ 2 * (∑ i ∈ S, w i) - ∑ i, w i := by
  classical
  constructor
  · rintro h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    have hsign := (mem_thresholdSigns w q s).mp hs
    rw [← weighted_posSet w s hsign.1]
    exact hsign.2
  · intro h
    let s (i : Fin k) : ℤ := if i ∈ S then 1 else -1
    have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by by_cases hi : i ∈ S <;> simp [s, hi]
    have hsS : posSet s = S := by ext i; by_cases hi : i ∈ S <;> simp [posSet, s, hi]
    apply mem_image.mpr
    refine ⟨s, (mem_thresholdSigns w q s).mpr ⟨hs, ?_⟩, hsS⟩
    rwa [weighted_posSet w s hs, hsS]

private theorem exchange_loss {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (S : Finset (Fin k)) (i j : Fin k) (hi : i ∈ S) (hj : j ∉ S)
    (hwin : S ∈ (thresholdSigns w q).image posSet)
    (hlose : insert j (S.erase i) ∉ (thresholdSigns w q).image posSet) :
    w j < w i := by
  classical
  have hweight := sum_erase_add _ w hi
  have hne : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  rw [threshold_posSet] at hwin hlose
  rw [sum_insert hne] at hlose
  omega

private theorem weighted_cycle_impossible {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (E₁ E₂ D₁ D₂ : Finset (Fin k))
    (hUnion : E₁ ∪ E₂ = D₁ ∪ D₂) (hInter : E₁ ∩ E₂ = D₁ ∩ D₂)
    (hFirst : E₁ ∈ (thresholdSigns w q).image posSet)
    (hSecond : E₂ ∈ (thresholdSigns w q).image posSet)
    (hDiagFirst : D₁ ∉ (thresholdSigns w q).image posSet)
    (hDiagSecond : D₂ ∉ (thresholdSigns w q).image posSet) : False := by
  have hsum := sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := w)
  rw [hUnion, hInter, sum_union_inter] at hsum
  rw [threshold_posSet] at hFirst hSecond hDiagFirst hDiagSecond
  omega

private theorem missing_twin_loses {k : ℕ} {F M : Finset (Finset (Fin k))}
    (hgen : ∀ S ∈ F, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    {S : Finset (Fin k)} (hS : S ∈ M) {i j j' : Fin k} (hi : i ∈ S)
    (hj : j ∉ S) (hj' : j' ∉ S) (hjj' : j ≠ j')
    (htwin : ∀ U ∈ M, j ∈ U → j' ∈ U) :
    insert j (S.erase i) ∉ F := by
  intro hwin
  obtain ⟨U, hU, hsub⟩ := hgen _ hwin
  have hj'U : j' ∉ U := by
    intro h
    rcases mem_insert.mp (hsub h) with heq | herase
    · exact hjj'.symm heq
    · exact hj' (mem_of_mem_erase herase)
  have hjU : j ∉ U := fun h => hj'U (htwin U hU h)
  have hUerase : U ⊆ S.erase i := by
    intro v hv
    rcases mem_insert.mp (hsub hv) with rfl | herase
    · exact (hjU hv).elim
    · exact herase
  have hUS : U = S := hanti U hU S hS (hUerase.trans (erase_subset _ _))
  exact (notMem_erase _ _) (hUerase (hUS ▸ hi))

private theorem incomparable_repeat_impossible {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    {S T : Finset (Fin k)} (hS : S ∈ M) (hT : T ∈ M)
    {i i' j j' : Fin k} (hii' : i ≠ i') (hjj' : j ≠ j')
    (hiS : i ∈ S) (hiT : i ∉ T) (hjS : j ∉ S) (hjT : j ∈ T)
    (htwinI : ∀ U ∈ M, i ∈ U ↔ i' ∈ U)
    (htwinJ : ∀ U ∈ M, j ∈ U ↔ j' ∈ U) : False := by
  have hj'S : j' ∉ S := fun h => hjS ((htwinJ S hS).mpr h)
  have hi'T : i' ∉ T := fun h => hiT ((htwinI T hT).mpr h)
  have hL := missing_twin_loses hgen hanti hS hiS hjS hj'S hjj'
    (fun U hU => (htwinJ U hU).mp)
  have hR := missing_twin_loses hgen hanti hT hjT hiT hi'T hii'
    (fun U hU => (htwinI U hU).mp)
  exact (not_lt_of_ge (exchange_loss w q S i j hiS hjS (hsub hS) hL).le)
    (exchange_loss w q T j i hjT hiT (hsub hT) hR)


def rowOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (S : Finset ι) : Finset (mixed M) :=
  univ.filter (fun W => S ∈ W.val)

private theorem rowOf_reflects_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Finset (Finset ι)} {S T : Finset ι} (hS : S ∈ M) (hT : T ∈ M)
    (h : rowOf M S ⊆ rowOf M T) : S ⊆ T := by
  intro i hiS
  by_contra hiT
  let W := M.filter (fun U => i ∈ U)
  have hwS : S ∈ W := mem_filter.mpr ⟨hS, hiS⟩
  have hwT : T ∉ W := fun h => hiT (mem_filter.mp h).2
  have hw : W ∈ mixed M := mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ i), ⟨S, hwS⟩, fun hWM => hwT (hWM.symm ▸ hT)⟩
  have hrow : (⟨W, hw⟩ : mixed M) ∈ rowOf M S := by simp [rowOf, hwS]
  exact hwT ((mem_filter.mp (h hrow)).2)

private theorem rows_antichain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι))
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    (M.image (rowOf M)).card = M.card ∧
      IsAntichain (· ⊆ ·) (M.image (rowOf M) : Set (Finset (mixed M))) := by
  constructor
  · apply card_image_of_injOn
    intro S hS T hT heq
    apply hanti S hS T hT
    exact rowOf_reflects_subset hS hT heq.subset
  · intro U hU V hV hUV hsub
    obtain ⟨S, hS, rfl⟩ := mem_image.mp (show U ∈ M.image (rowOf M) from hU)
    obtain ⟨T, hT, rfl⟩ := mem_image.mp (show V ∈ M.image (rowOf M) from hV)
    exact hUV (congrArg (rowOf M) (hanti S hS T hT (rowOf_reflects_subset hS hT hsub)))

private theorem mixed_card_eq_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (hfour : M.card = 4) (hbound : (mixed M).card ≤ 4)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    (mixed M).card = 4 := by
  obtain ⟨hcard, hrows⟩ := rows_antichain M hanti
  have hsperner := hrows.sperner
  rw [hcard, hfour, Fintype.card_coe] at hsperner
  interval_cases h : (mixed M).card
  all_goals first | rfl | norm_num at hsperner


private theorem pattern_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Finset (Finset ι)} {S : Finset ι} (hS : S ∈ M)
    {W : Finset (Finset ι)} {i : ι} (hi : i ∈ axesAt M W) :
    S ∈ W ↔ i ∈ S := by
  rw [← (mem_filter.mp hi).2]
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hS,h⟩⟩

private theorem row_mem_of_pattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Finset (Finset ι)} (W : mixed M) {S : Finset ι} (hS : S ∈ W.val) : S ∈ M := by
  obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp W.property).1
  rw [← hi] at hS
  exact (mem_filter.mp hS).1

private theorem only_singleton_of_incomparable {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (W V : mixed M) (hWV : ¬ W.val ⊆ V.val) (hVW : ¬ V.val ⊆ W.val) :
    (axesAt M W.val).card ≤ 1 ∨ (axesAt M V.val).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,hi,i',hi',hii'⟩ := one_lt_card.mp h.1
  obtain ⟨j,hj,j',hj',hjj'⟩ := one_lt_card.mp h.2
  obtain ⟨S,hSW,hSV⟩ := not_subset.mp hWV
  obtain ⟨T,hTV,hTW⟩ := not_subset.mp hVW
  have hS := row_mem_of_pattern W hSW
  have hT := row_mem_of_pattern V hTV
  exact incomparable_repeat_impossible w q M hsub hgen hanti hS hT hii' hjj'
    ((pattern_membership hS hi).mp hSW) (fun h => hTW ((pattern_membership hT hi).mpr h))
    (fun h => hSV ((pattern_membership hS hj).mpr h)) ((pattern_membership hT hj).mp hTV)
    (fun _ hU => (pattern_membership hU hi).symm.trans (pattern_membership hU hi'))
    (fun _ hU => (pattern_membership hU hj).symm.trans (pattern_membership hU hj'))

private theorem labelled_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (hfour : M.card = 4) (hbound : (mixed M).card ≤ 4)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    ∃ e : mixed M ≃ Fin 4,
      let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      R.card = 4 ∧ (∀ S ∈ R, S.Nonempty ∧ S ≠ univ) ∧
        (∀ S ∈ R, ∀ T ∈ R, S ⊆ T → S = T) := by
  let e := (mixed M).equivFinOfCardEq (mixed_card_eq_four M hfour hbound hanti)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, hfour]
    intro S hS T hT heq
    exact hanti S hS T hT (rowOf_reflects_subset hS hT ((map_injective _ heq).subset))
  · intro U hU
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
    obtain ⟨T,hT,hne⟩ := exists_mem_ne (s := M) (by omega) S
    constructor
    · by_contra hn
      have h := rowOf_reflects_subset hS hT (map_subset_map (f := e.toEmbedding) |>.mp
        (by rw [not_nonempty_iff_eq_empty.mp hn]; exact empty_subset _))
      exact hne (hanti S hS T hT h).symm
    · intro heq
      have h := rowOf_reflects_subset hT hS (map_subset_map (f := e.toEmbedding) |>.mp
        (by rw [heq]; exact subset_univ _))
      exact hne (hanti T hT S hS h)
  · intro U hU V hV hsub
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hV
    rw [hanti S hS T hT (rowOf_reflects_subset hS hT (map_subset_map.mp hsub))]


private def maskOf {ι : Type*} [DecidableEq ι] (M : Finset (Finset ι)) (i : ι) :
    Finset (Finset ι) := M.filter (fun S => i ∈ S)

private theorem maskOf_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (i : ι) (h : (maskOf M i).Nonempty) (hne : maskOf M i ≠ M) :
    maskOf M i ∈ mixed M :=
  mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), h, hne⟩

private def rowLift {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (M : Finset (Finset ι)) (e : mixed M ↪ β) (S : Finset β) : Finset ι :=
  univ.filter (fun i => maskOf M i = M ∨ ∃ h : maskOf M i ∈ mixed M, e ⟨maskOf M i, h⟩ ∈ S)

private theorem rowLift_subset_iff {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (M : Finset (Finset ι)) (e : mixed M ↪ β) {S : Finset ι} (hS : S ∈ M)
    (T : Finset β) : S ⊆ rowLift M e T ↔ (rowOf M S).map e ⊆ T := by
  constructor
  · intro h x hx
    obtain ⟨W, hW, rfl⟩ := mem_map.mp hx
    have hSW := (mem_filter.mp hW).2
    obtain ⟨i, _, heq⟩ := mem_image.mp (mem_filter.mp W.property).1
    change maskOf M i = W.val at heq
    have hSi : S ∈ maskOf M i := heq.symm ▸ hSW
    have hi : i ∈ S := (mem_filter.mp hSi).2
    rcases (mem_filter.mp (h hi)).2 with hall | ⟨hw, ht⟩
    · exact ((mem_filter.mp W.property).2.2 (heq.symm.trans hall)).elim
    · rwa [show (⟨maskOf M i, hw⟩ : mixed M) = W from Subtype.ext heq] at ht
  · intro h i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases heq : maskOf M i = M
    · exact Or.inl heq
    · have hSi : S ∈ maskOf M i := mem_filter.mpr ⟨hS, hi⟩
      have hw := maskOf_mixed M i ⟨S, hSi⟩ heq
      exact Or.inr ⟨hw, h (mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hSi⟩))⟩

private theorem rowLift_row {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (M : Finset (Finset ι)) (e : mixed M ↪ β) {S : Finset ι} (hS : S ∈ M) :
    rowLift M e ((rowOf M S).map e) = S := by
  apply Subset.antisymm _ ((rowLift_subset_iff M e hS _).mpr Subset.rfl)
  intro i hi
  rcases (mem_filter.mp hi).2 with heq | ⟨h, hm⟩
  · have hSi : S ∈ maskOf M i := heq.symm ▸ hS
    exact (mem_filter.mp hSi).2
  · have hSi : S ∈ maskOf M i := (mem_filter.mp ((mem_map' e).mp hm)).2
    exact (mem_filter.mp hSi).2

private theorem rowLift_union {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (M : Finset (Finset ι)) (e : mixed M ↪ β) (E D : Finset β) :
    rowLift M e (E ∪ D) = rowLift M e E ∪ rowLift M e D := by
  ext i
  by_cases h : maskOf M i ∈ mixed M <;> simp [rowLift, h]
  tauto

private theorem rowLift_inter {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (M : Finset (Finset ι)) (e : mixed M ↪ β) (E D : Finset β) :
    rowLift M e (E ∩ D) = rowLift M e E ∩ rowLift M e D := by
  ext i
  by_cases h : maskOf M i ∈ mixed M <;> simp [rowLift, h]
  tauto

private theorem no_labelled_cycle {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (e : mixed M ↪ Fin 4)
    (hR : M.image (fun S => (rowOf M S).map e) = {{0,1},{0,2},{1,3},{2,3}}) : False := by
  let E₁ : Finset (Fin 4) := {0,1}
  let E₂ : Finset (Fin 4) := {2,3}
  let D₁ : Finset (Fin 4) := {0,3}
  let D₂ : Finset (Fin 4) := {1,2}
  have win (E : Finset (Fin 4)) (hE : E ∈ M.image (fun S => (rowOf M S).map e)) :
      rowLift M e E ∈ (thresholdSigns w q).image posSet := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hE
    simpa [rowLift_row M e hS] using hsub hS
  have lose (D : Finset (Fin 4))
      (hD : ∀ U ∈ ({{0,1},{0,2},{1,3},{2,3}} : Finset (Finset (Fin 4))), ¬ U ⊆ D) :
      rowLift M e D ∉ (thresholdSigns w q).image posSet := by
    intro h
    obtain ⟨S,hS,hSD⟩ := hgen _ h
    have hRow := mem_image_of_mem (fun S => (rowOf M S).map e) hS
    rw [hR] at hRow
    exact hD _ hRow ((rowLift_subset_iff M e hS D).mp hSD)
  apply weighted_cycle_impossible w q (rowLift M e E₁) (rowLift M e E₂)
    (rowLift M e D₁) (rowLift M e D₂)
  · rw [← rowLift_union, ← rowLift_union]
    congr 1
    decide
  · rw [← rowLift_inter, ← rowLift_inter]
    congr 1
  · apply win
    rw [hR]
    decide
  · apply win
    rw [hR]
    decide
  · exact lose D₁ (by decide)
  · exact lose D₂ (by decide)

end D5.S3.Combinatorics.Polycubes.FourPatternIncidence


namespace CenterWeights

private theorem removed_sum {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (w : ι → ℤ) (i : ι) (hi : i ∈ A) :
    (∑ k ∈ A.erase i, w k) = (∑ k ∈ A, w k) - w i := by
  have h := sum_erase_add A w hi
  omega

private theorem single_center {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (w : ι → ℤ) (u v z q : ℤ)
    (hwin : q ≤ (∑ i ∈ A, w i) + u) (hleaves : q ≤ u+v+z)
    (hlose : ∀ i ∈ A, (∑ j ∈ A.erase i, w j) + u + v < q)
    (hpartial : ∀ i ∈ A, A.card > 1 → w i + u + z < q) :
    A.card ≤ 1 := by
  by_contra! hn
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  have h := hlose i hi
  rw [removed_sum A w i hi] at h
  have hi' := hpartial i hi hn
  omega

end CenterWeights

namespace D5.S3.Combinatorics.Polycubes.FourPatternIncidence

variable {k : ℕ} (M : Finset (Finset (Fin k))) (e : mixed M ≃ Fin 4)

private def col (j : Fin 4) := axesAt M (e.symm j).val
private def base := univ.filter (fun i : Fin k => maskOf M i = M)

private theorem col_mem (j : Fin 4) (i : Fin k) : i ∈ col M e j ↔
    maskOf M i = (e.symm j).val := by
  simp [col,axesAt,maskOf]
  rfl

private theorem col_disjoint {i j : Fin 4} (h : i ≠ j) : Disjoint (col M e i) (col M e j) := by
  refine disjoint_left.mpr fun a ha hb => h (e.symm.injective (Subtype.ext ?_))
  exact ((col_mem M e i a).mp ha).symm.trans ((col_mem M e j a).mp hb)

private theorem base_disjoint (j : Fin 4) : Disjoint (base M) (col M e j) := by
  refine disjoint_left.mpr fun a ha hb => (mem_filter.mp (e.symm j).property).2.2 ?_
  exact ((col_mem M e j a).mp hb).symm.trans (mem_filter.mp ha).2

private theorem lift_insert {j : Fin 4} {T : Finset (Fin 4)} (hj : j ∉ T) :
    rowLift M e.toEmbedding (insert j T) = col M e j ∪ rowLift M e.toEmbedding T ∧
      Disjoint (col M e j) (rowLift M e.toEmbedding T) := by
  have heq (a : Fin k) (h : maskOf M a ∈ mixed M) :
      e ⟨maskOf M a,h⟩ = j ↔ a ∈ col M e j := by
    rw [col_mem]
    exact ⟨fun h' => congrArg Subtype.val (e.eq_symm_apply.mpr h'),
      fun h' => e.eq_symm_apply.mp (Subtype.ext h')⟩
  constructor
  · ext a
    simp only [rowLift, mem_union, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
      mem_insert]
    constructor
    · rintro (h | ⟨h, h'|h'⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl ((heq _ h).mp h')
      · exact Or.inr (Or.inr ⟨h,h'⟩)
    · rintro (ha | h|⟨h,h'⟩)
      · have h : maskOf M a ∈ mixed M := ((col_mem M e j a).mp ha).symm ▸ (e.symm j).property
        exact Or.inr ⟨h,Or.inl ((heq _ h).mpr ha)⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Or.inr h'⟩
  · refine disjoint_left.mpr fun a ha hb => ?_
    rcases (mem_filter.mp hb).2 with h|⟨h,h'⟩
    · exact disjoint_left.mp (base_disjoint M e j) (mem_filter.mpr ⟨mem_univ _,h⟩) ha
    · exact hj (((heq _ h).mpr ha) ▸ h')

private theorem lift_sum (w : Fin k → ℤ) (T : Finset (Fin 4)) :
    ∑ i ∈ rowLift M e.toEmbedding T, w i =
      (∑ i ∈ base M, w i) + ∑ j ∈ T, ∑ i ∈ col M e j, w i := by
  induction T using Finset.induction_on with
  | empty => simp [rowLift,base]
  | @insert j T hj ih =>
    obtain ⟨heq,hd⟩ := lift_insert M e hj
    rw [heq,sum_union hd,ih,sum_insert hj]
    ring

private theorem lifted_score (w : Fin k → ℤ) (q : ℤ)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (S : Finset (Fin 4)) (h : S ∈ M.image (fun T => (rowOf M T).map e.toEmbedding)) :
    2 * (∑ j ∈ S, ∑ i ∈ col M e j, w i) ≥ q + (∑ i,w i) - 2 * (∑ i ∈ base M, w i) := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  have hwin := (threshold_posSet w q T).mp (hsub hT)
  rw [← rowLift_row M e.toEmbedding hT, lift_sum] at hwin
  omega

private theorem proper_center_loses (w : Fin k → ℤ) (q : ℤ)
    {L : Finset (Fin 4)} (C : Finset (Fin k)) (hC : C ⊂ col M e 0)
    (h0 : 0 ∉ L)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hL : ∀ U ∈ M.image (fun T => (rowOf M T).map e.toEmbedding), ¬ U ⊆ L) :
    C ∪ rowLift M e.toEmbedding L ∉ (thresholdSigns w q).image posSet := by
  intro h
  obtain ⟨T,hT,hTS⟩ := hgen _ h
  have hMap : (rowOf M T).map e.toEmbedding ⊆ insert 0 L := by
    apply (rowLift_subset_iff M _ hT _).mp
    rw [(lift_insert M e h0).1]
    exact hTS.trans (union_subset_union hC.le Subset.rfl)
  have hAbs : (0 : Fin 4) ∉ (rowOf M T).map e.toEmbedding := by
    intro h0T
    have hAll : col M e 0 ⊆ T := by
      intro i hi
      have hti : T ∈ (e.symm 0).val := by
        simpa [mem_map_equiv,rowOf] using h0T
      exact (pattern_membership hT hi).mp hti
    have hsub : col M e 0 ⊆ C := by
      intro i hi
      rcases mem_union.mp (hTS (hAll hi)) with hc|hL'
      · exact hc
      · exact (disjoint_left.mp (lift_insert M e h0).2 hi hL').elim
    exact hC.ne (Subset.antisymm hC.le hsub)
  apply hL _ (mem_image_of_mem _ hT)
  intro i hi
  rcases mem_insert.mp (hMap hi) with rfl|h
  · exact (hAbs hi).elim
  · exact h

private theorem partial_score (w : Fin k → ℤ) (q : ℤ)
    {L : Finset (Fin 4)} (C : Finset (Fin k)) (hC : C ⊂ col M e 0)
    (h0 : 0 ∉ L)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hL : ∀ U ∈ M.image (fun T => (rowOf M T).map e.toEmbedding), ¬ U ⊆ L) :
    2 * (∑ i ∈ C, w i) + 2 * (∑ j ∈ L, ∑ i ∈ col M e j, w i) <
      q + (∑ i,w i) - 2 * (∑ i ∈ base M, w i) := by
  have hLose := proper_center_loses M e w q C hC h0 hgen hL
  rw [threshold_posSet,sum_union ((lift_insert M e h0).2.mono_left hC.le),lift_sum] at hLose
  omega

private theorem central_size_in_triangle {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (e : mixed M ≃ Fin 4)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hR : M.image (fun T => (rowOf M T).map e.toEmbedding) = {{0},{1,2},{1,3},{2,3}}) :
    (col M e 0).card ≤ 1 := by
  let f (j : Fin 4) : ℤ := ∑ i ∈ col M e j, 2*w i
  let Q := q + (∑ i,w i) - 2 * (∑ i ∈ base M, w i)
  have hWin (S : Finset (Fin 4))
      (h : S ∈ ({{0},{1,2},{1,3},{2,3}} : Finset (Finset (Fin 4)))) :
      Q ≤ ∑ j ∈ S, f j := by
    have hh := lifted_score M e w q hsub S (hR.symm ▸ h)
    simpa only [Q,f,← mul_sum] using hh
  have hC : Q ≤ ∑ i ∈ col M e 0, 2*w i := by simpa [f] using hWin {0} (by decide)
  have hPair : Q ≤ f 1 + f 2 := by rw [← sum_pair (by decide : (1 : Fin 4) ≠ 2)]; exact hWin _ (by decide)
  apply CenterWeights.single_center _ (fun i => 2*w i) 0 (f 1) (f 2) Q (by simpa using hC) (by simpa using hPair)
  · intro i hi
    have h := partial_score M e w q _ (erase_ssubset hi) (L := {1}) (by decide) hgen
        (by rw [hR]; decide)
    simpa only [Q,f,sum_singleton,← mul_sum,add_zero] using h
  · intro i hi hc
    have hProper : ({i} : Finset (Fin k)) ⊂ col M e 0 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,?_⟩
      intro h
      rw [← h,card_singleton] at hc
      omega
    have h := partial_score M e w q _ hProper (L := {2}) (by decide) hgen
        (by rw [hR]; decide)
    simpa only [Q,f,sum_singleton,← mul_sum,add_zero] using h

private theorem central_size_in_star {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (e : mixed M ≃ Fin 4)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hR : M.image (fun T => (rowOf M T).map e.toEmbedding) = {{0,1},{0,2},{0,3},{1,2,3}}) :
    (col M e 0).card ≤ 1 := by
  let f (j : Fin 4) : ℤ := ∑ i ∈ col M e j, 2*w i
  let Q := q + (∑ i,w i) - 2 * (∑ i ∈ base M, w i)
  have hWin (S : Finset (Fin 4))
      (h : S ∈ ({{0,1},{0,2},{0,3},{1,2,3}} : Finset (Finset (Fin 4)))) :
      Q ≤ ∑ j ∈ S, f j := by
    have hh := lifted_score M e w q hsub S (hR.symm ▸ h)
    simpa only [Q,f,← mul_sum] using hh
  have hC : Q ≤ (∑ i ∈ col M e 0, 2*w i) + f 1 := by
    simpa [f, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using hWin {0,1} (by decide)
  have hTriple : Q ≤ f 1 + f 2 + f 3 := by
    have h := hWin {1,2,3} (by decide)
    rw [sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
    omega
  apply CenterWeights.single_center _ (fun i => 2*w i) (f 1) (f 2) (f 3) Q hC hTriple
  · intro i hi
    have h := partial_score M e w q _ (erase_ssubset hi) (L := {1,2}) (by decide) hgen
      (by rw [hR]; decide)
    rw [sum_pair (by decide : (1 : Fin 4) ≠ 2)] at h
    simp only [Q,f,← mul_sum]
    omega
  · intro i hi hc
    have hProper : ({i} : Finset (Fin k)) ⊂ col M e 0 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,?_⟩
      intro h
      rw [← h,card_singleton] at hc
      omega
    have h := partial_score M e w q _ hProper (L := {1,3}) (by decide) hgen
      (by rw [hR]; decide)
    rw [sum_pair (by decide : (1 : Fin 4) ≠ 3),sum_singleton] at h
    simp only [Q,f,← mul_sum]
    omega

end D5.S3.Combinatorics.Polycubes.FourPatternIncidence

namespace FourPatterns

abbrev Rows := Finset (Finset (Fin 4))

def singletonRows : Rows := {{0},{1},{2},{3}}
def triangleAndSingleton : Rows := {{0},{1,2},{1,3},{2,3}}
def triangleAndTail : Rows := {{0,1},{0,2},{1,2},{0,3}}
def starAndTriple : Rows := {{0,1},{0,2},{0,3},{1,2,3}}
private def cycle : Rows := {{0,1},{0,2},{1,3},{2,3}}
def tripleRows : Rows := {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}

private def reps : Finset Rows :=
  {singletonRows, triangleAndSingleton, triangleAndTail, starAndTriple, cycle, tripleRows}

def liftRows (e : Equiv.Perm (Fin 4)) (R : Rows) : Rows :=
  R.image (fun S => S.image e)

private def peers (S : Finset (Fin 4)) (m : ℕ) : Rows :=
  univ.filter (fun T => T.card = m ∧ ¬ T ⊆ S ∧ ¬ S ⊆ T)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem with_row (R : Rows) (hcard : R.card = 4)
    (hproper : ∀ T ∈ R, T.Nonempty ∧ T ≠ univ)
    (hanti : ∀ T ∈ R, ∀ U ∈ R, T ⊆ U → T = U)
    (S : Finset (Fin 4)) (hS : S ∈ R) (hs : S.card = 1 ∨ S.card = 3) :
    ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧ R = insert S (peers S m) := by
  let Q := R.erase S
  have hQ : Q.card = 3 := by simp [Q,card_erase_of_mem hS,hcard]
  have hOpp (T : Finset (Fin 4)) (ht : T ∈ Q) : ¬ T ⊆ S ∧ ¬ S ⊆ T := by
    obtain ⟨hne,hT⟩ := mem_erase.mp ht
    exact ⟨fun h => hne (hanti _ hT _ hS h),fun h => hne (hanti _ hS _ hT h).symm⟩
  have hsize (T : Finset (Fin 4)) (ht : T ∈ Q) : 1 ≤ T.card ∧ T.card ≤ 3 := by
    obtain ⟨hn,hu⟩ := hproper T (mem_of_mem_erase ht)
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ T,hu⟩)
    simp only [card_univ,Fintype.card_fin] at hlt
    exact ⟨card_pos.mpr hn,by omega⟩
  have hsame (T : Finset (Fin 4)) (ht : T ∈ Q) (U : Finset (Fin 4)) (hu : U ∈ Q) :
      T.card = U.card := by
    by_contra hne
    have hbad : ∀ A B C : Finset (Fin 4), (A.card = 1 ∨ A.card = 3) →
        ¬ B ⊆ A → ¬ A ⊆ B → ¬ C ⊆ A → ¬ A ⊆ C →
        B.card ≠ C.card → ¬ B ⊆ C → ¬ C ⊆ B →
        (univ.filter (fun D : Finset (Fin 4) => ¬ D ⊆ A ∧ ¬ A ⊆ D ∧
          ¬ D ⊆ B ∧ ¬ B ⊆ D ∧ ¬ D ⊆ C ∧ ¬ C ⊆ D)).card = 0 := by decide
    have htu : T ≠ U := fun he => hne (congrArg Finset.card he)
    have hmore : ∃ D ∈ Q, D ≠ T ∧ D ≠ U := by
      by_contra! h
      have hle : Q.card ≤ 2 := by
        have hsub : Q ⊆ {T,U} := fun i hi => by simp; by_cases he : i = T; exact Or.inl he; exact Or.inr (h i hi he)
        simpa [htu] using card_le_card hsub
      omega
    obtain ⟨D,hd,hdt,hdu⟩ := hmore
    have hcmp (A : Finset (Fin 4)) (ha : A ∈ Q) (B : Finset (Fin 4)) (hb : B ∈ Q)
        (hne : A ≠ B) : ¬ A ⊆ B := fun h =>
      hne (hanti _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) h)
    have hnil := hbad S T U hs (hOpp T ht).1 (hOpp T ht).2 (hOpp U hu).1 (hOpp U hu).2 hne
      (hcmp T ht U hu htu) (hcmp U hu T ht htu.symm)
    have hmem : D ∈ (univ.filter (fun X : Finset (Fin 4) => ¬ X ⊆ S ∧ ¬ S ⊆ X ∧
          ¬ X ⊆ T ∧ ¬ T ⊆ X ∧ ¬ X ⊆ U ∧ ¬ U ⊆ X)) := mem_filter.mpr
      ⟨mem_univ _,(hOpp D hd).1,(hOpp D hd).2,(hcmp D hd T ht hdt),(hcmp T ht D hd hdt.symm),
        (hcmp D hd U hu hdu),(hcmp U hu D hd hdu.symm)⟩
    rw [card_eq_zero.mp hnil] at hmem
    exact notMem_empty _ hmem
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < Q.card by omega)
  have hsub : Q ⊆ peers S T.card := fun U hu => mem_filter.mpr
      ⟨mem_univ _,hsame U hu T ht,hOpp U hu⟩
  have hlim : ∀ S : Finset (Fin 4), (S.card = 1 ∨ S.card = 3) →
      ∀ m : Fin 4, (peers S m).card ≤ 3 := by decide
  have hsz := hsize T ht
  have hEq := eq_of_subset_of_card_le hsub ((hlim S hs ⟨T.card,by omega⟩).trans hQ.ge)
  exact ⟨T.card,by omega,by rw [← hEq]; exact (insert_erase hS).symm⟩

private def pairs : Rows := univ.filter (fun S => S.card = 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem covers_all (R : Rows) (hcard : R.card = 4) (hnone : ∀ S ∈ R, S.Nonempty ∧ S ≠ univ)
    (hanti : ∀ S ∈ R, ∀ T ∈ R, S ⊆ T → S = T) :
    ∃ e : Equiv.Perm (Fin 4), ∃ P ∈ reps, liftRows e P = R := by
  by_cases h : ∃ S ∈ R, S.card = 1 ∨ S.card = 3
  · obtain ⟨S,hS,hs⟩ := h
    obtain ⟨m,hm,heq⟩ := with_row R hcard hnone hanti S hS hs
    have hrep : ∀ S : Finset (Fin 4), (S.card = 1 ∨ S.card = 3) →
        ∀ m : Fin 4, (peers S m).card = 3 →
        ∃ e : Equiv.Perm (Fin 4), ∃ P ∈ reps, liftRows e P = insert S (peers S m) := by decide
    have hn : (peers S m).card = 3 := by
      have hnot : S ∉ peers S m := by simp [peers]
      rw [heq,card_insert_of_notMem hnot] at hcard
      omega
    rw [heq]
    exact hrep S hs ⟨m,by omega⟩ hn
  · push Not at h
    have hsub : R ⊆ pairs := by
      intro S hS
      obtain ⟨hp,hu⟩ := hnone S hS
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,hu⟩)
      simp only [card_univ,Fintype.card_fin] at hlt
      have hne := card_pos.mpr hp
      have h' := h S hS
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have hsize : pairs.card = 6 := by decide
    have hmiss : (pairs \ R).card = 2 := by rw [card_sdiff_of_subset hsub,hsize,hcard]
    obtain ⟨A,B,hne,heq⟩ := card_eq_two.mp hmiss
    have hrep : ∀ A B : Finset (Fin 4), A ∈ pairs → B ∈ pairs → A ≠ B →
        ∃ e : Equiv.Perm (Fin 4), ∃ P ∈ reps, liftRows e P = pairs \ {A,B} := by decide
    have hA : A ∈ pairs := (mem_sdiff.mp (heq.symm ▸ (by simp : A ∈ ({A,B} : Rows)))).1
    have hB : B ∈ pairs := (mem_sdiff.mp (heq.symm ▸ (by simp : B ∈ ({A,B} : Rows)))).1
    have hr : pairs \ {A,B} = R := by
      rw [← heq]
      ext X
      simp only [mem_sdiff]
      exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun hx => ⟨hsub hx,fun h => h.2 hx⟩⟩
    rw [← hr]
    exact hrep A B hA hB hne

end FourPatterns

namespace D5.S3.Combinatorics.Polycubes.FourPatternIncidence

/-- Reduction preserves the antichain. Lifting both diagonals back to axes
excludes the four-cycle even in the presence of unanimous groups. -/
private theorem classified_threshold_rows {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (hfour : M.card = 4) (hbound : (mixed M).card ≤ 4)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    ∃ e : mixed M ≃ Fin 4, let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      R = FourPatterns.singletonRows ∨ R = FourPatterns.triangleAndSingleton ∨
      R = FourPatterns.triangleAndTail ∨ R = FourPatterns.starAndTriple ∨ R = FourPatterns.tripleRows := by
  obtain ⟨e, hcard, hproper, hrows⟩ := labelled_rows M hfour hbound hanti
  obtain ⟨p, P, hP, heq⟩ := FourPatterns.covers_all _ hcard hproper hrows
  let e' := e.trans p.symm
  have hEq : M.image (fun S => (rowOf M S).map e'.toEmbedding) = P := by
    let mapBack (S : Finset (Fin 4)) := S.map p.symm.toEmbedding
    calc
      _ = (M.image (fun S => (rowOf M S).map e.toEmbedding)).image mapBack := by
        rw [image_image]
        simp only [mapBack, Function.comp_def, map_map, e']
        rfl
      _ = (FourPatterns.liftRows p P).image mapBack := by rw [heq]
      _ = P := by
        unfold FourPatterns.liftRows
        rw [image_image]
        have hback (S : Finset (Fin 4)) : mapBack (S.image p) = S := by
          ext i
          simp [mapBack, mem_map_equiv]
        simp only [Function.comp_def, hback, image_id']
  refine ⟨e', ?_⟩
  dsimp only
  rw [hEq]
  unfold FourPatterns.reps at hP
  simp only [mem_insert, mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact (no_labelled_cycle w q M hsub hgen e'.toEmbedding hEq).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end D5.S3.Combinatorics.Polycubes.FourPatternIncidence


private def Comparable (R : FourPatterns.Rows) (i j : Fin 4) : Prop :=
  (∀ S ∈ R, i ∈ S → j ∈ S) ∨ (∀ S ∈ R, j ∈ S → i ∈ S)

private instance (R : FourPatterns.Rows) (i j : Fin 4) : Decidable (Comparable R i j) := by
  unfold Comparable
  infer_instance

def Allowed (R : FourPatterns.Rows) (L : Finset (Fin 4)) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, Comparable R i j

instance (R : FourPatterns.Rows) (L : Finset (Fin 4)) : Decidable (Allowed R L) := by
  unfold Allowed
  infer_instance

private theorem permitted_repeat {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (e : mixed M ≃ Fin 4) :
    let n (i : Fin 4) := (axesAt M (e.symm i).val).card
    let R := M.image (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding)
    (∀ i, 0 < n i) ∧ Allowed R (univ.filter (fun i => 1 < n i)) := by
  intro n R
  constructor
  · intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp (e.symm i).property).1
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    have hc : (e.symm i).val ⊆ (e.symm j).val ∨ (e.symm j).val ⊆ (e.symm i).val := by
      by_contra! h
      rcases FourPatternIncidence.only_singleton_of_incomparable w q M hsub hgen hanti
        (e.symm i) (e.symm j) h.1 h.2 with h'|h'
      · exact (not_lt_of_ge h') h₁
      · exact (not_lt_of_ge h') h₂
    have rel (a b : Fin 4) (hab : (e.symm a).val ⊆ (e.symm b).val) :
        ∀ S ∈ R, a ∈ S → b ∈ S := by
      intro S hS
      obtain ⟨U,_,rfl⟩ := mem_image.mp hS
      simp only [mem_map_equiv,FourPatternIncidence.rowOf,mem_filter,mem_univ,true_and]
      exact fun h => hab h
    exact hc.imp (rel i j) (rel j i)


namespace D5.S3.Combinatorics.Polycubes.FourPatternIncidence

/-- Four minimal threshold sets on at most four mixed patterns have one of five
reduced shapes. Repeated columns are comparable, and both possible centers are singleton. -/
theorem classification {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k)))
    (hm : M.card = 4) (hb : (mixed M).card ≤ 4)
    (hanti : ∀ S ∈ M, ∀ U ∈ M, S ⊆ U → S = U)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S) :
    (mixed M).card = 4 ∧ -(∑ i,w i) < q ∧
    (∃ e : mixed M ≃ Fin 4, let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      R = FourPatterns.singletonRows ∨ R = FourPatterns.triangleAndSingleton ∨
      R = FourPatterns.triangleAndTail ∨ R = FourPatterns.starAndTriple ∨ R = FourPatterns.tripleRows) ∧
    ∀ e : mixed M ≃ Fin 4,
      let n (i : Fin 4) := (axesAt M (e.symm i).val).card
      let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      (∀ i, 0 < n i) ∧ Allowed R (univ.filter (fun i => 1 < n i)) ∧
      (R = FourPatterns.triangleAndSingleton → n 0 = 1) ∧
      (R = FourPatterns.starAndTriple → n 0 = 1) := by
  refine ⟨mixed_card_eq_four M hm hb hanti, ?_, classified_threshold_rows w q M hm hb hsub hgen hanti, ?_⟩
  · by_contra! h
    have hEmpty : (∅ : Finset (Fin k)) ∈ (thresholdSigns w q).image posSet := by
      apply (threshold_posSet w q ∅).mpr
      simpa using h
    obtain ⟨S, hS, hsub⟩ := hgen ∅ hEmpty
    obtain ⟨U, hU, hne⟩ := exists_mem_ne (s := M) (by omega) S
    exact hne (hanti S hS U hU (hsub.trans (empty_subset U))).symm
  · intro e
    obtain ⟨hn,hAllow⟩ := permitted_repeat w q M hsub hgen hanti e
    exact ⟨hn,hAllow,fun h => le_antisymm (central_size_in_triangle w q M e hsub hgen h) (hn 0),
      fun h => le_antisymm (central_size_in_star w q M e hsub hgen h) (hn 0)⟩

end D5.S3.Combinatorics.Polycubes.FourPatternIncidence
