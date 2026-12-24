/- GID: D5/S3/Combinatorics/Polycubes/FourPatternParityFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourPatternParityFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact star criterion for the maximal parity loss on four mixed patterns. -/
import D5.S3.Combinatorics.Polycubes.FourRowParityFill
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Powerset

/-! Omega original. Parity loss for four minimal feasible sets on four mixed groups. -/
set_option autoImplicit false
open Finset
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

namespace FourPatternIncidence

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


private def rowOf {ι : Type*} [Fintype ι] [DecidableEq ι]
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

end FourPatternIncidence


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

namespace FourPatternIncidence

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
    (hw : ∀ i, 0 ≤ w i)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (S : Finset (Fin 4)) :
    2 * (∑ j ∈ S, ∑ i ∈ col M e j, w i) ≥ q + (∑ i,w i) - 2 * (∑ i ∈ base M, w i) ↔
      ∃ U ∈ M.image (fun T => (rowOf M T).map e.toEmbedding), U ⊆ S := by
  have heq : rowLift M e.toEmbedding S ∈ (thresholdSigns w q).image posSet ↔
      ∃ U ∈ M.image (fun T => (rowOf M T).map e.toEmbedding), U ⊆ S := by
    constructor
    · intro h
      obtain ⟨T,hT,hTS⟩ := hgen _ h
      exact ⟨_,mem_image_of_mem _ hT,(rowLift_subset_iff M _ hT S).mp hTS⟩
    · rintro ⟨U,hU,hUS⟩
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hU
      have hTS := (rowLift_subset_iff M _ hT S).mpr hUS
      rw [threshold_posSet]
      have hwin := (threshold_posSet w q T).mp (hsub hT)
      have hm : ∑ j ∈ T, w j ≤ ∑ j ∈ rowLift M e.toEmbedding S, w j := by
        exact sum_le_sum_of_subset_of_nonneg hTS (fun i _ _ => hw i)
      omega
  rw [threshold_posSet,lift_sum] at heq
  exact Iff.trans (by omega : _ ↔ _) heq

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

private theorem central_size_in_triangle {k : ℕ} (w : Fin k → ℤ) (q : ℤ) (hw : ∀ i, 0 ≤ w i)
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
    have hh := (lifted_score M e w q hw hsub hgen S).mpr
      ⟨S,hR.symm ▸ h,Subset.rfl⟩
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

private theorem central_size_in_star {k : ℕ} (w : Fin k → ℤ) (q : ℤ) (hw : ∀ i, 0 ≤ w i)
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
    have hh := (lifted_score M e w q hw hsub hgen S).mpr
      ⟨S,hR.symm ▸ h,Subset.rfl⟩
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

end FourPatternIncidence

namespace FourPatterns

private abbrev Rows := Finset (Finset (Fin 4))

private def singletonRows : Rows := {{0},{1},{2},{3}}
private def triangleAndSingleton : Rows := {{0},{1,2},{1,3},{2,3}}
private def triangleAndTail : Rows := {{0,1},{0,2},{1,2},{0,3}}
private def starAndTriple : Rows := {{0,1},{0,2},{0,3},{1,2,3}}
private def cycle : Rows := {{0,1},{0,2},{1,3},{2,3}}
private def tripleRows : Rows := {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}

private def reps : Finset Rows :=
  {singletonRows, triangleAndSingleton, triangleAndTail, starAndTriple, cycle, tripleRows}

private def liftRows (e : Equiv.Perm (Fin 4)) (R : Rows) : Rows :=
  R.image (fun S => S.image e)

private def admissible (R : Rows) : Prop :=
  (∀ S ∈ R, S.Nonempty ∧ S ≠ univ) ∧
  (∀ S ∈ R, ∀ T ∈ R, S ⊆ T → S = T)

private instance (R : Rows) : Decidable (admissible R) := by unfold admissible; infer_instance

private def possible : Finset Rows :=
  (((univ : Finset (Finset (Fin 4))).filter (fun S => S.Nonempty ∧ S ≠ univ)).powersetCard 4).filter admissible

private def canonical : Finset Rows :=
  (univ : Finset (Equiv.Perm (Fin 4))).biUnion (fun e => reps.image (liftRows e))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem classification_computation : possible = canonical := by
  decide

private theorem covers_all (R : Rows) (hcard : R.card = 4) (hnone : ∀ S ∈ R, S.Nonempty ∧ S ≠ univ)
    (hanti : ∀ S ∈ R, ∀ T ∈ R, S ⊆ T → S = T) :
    ∃ e : Equiv.Perm (Fin 4), ∃ P ∈ reps, liftRows e P = R := by
  have h : R ∈ possible := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨fun S hS => mem_filter.mpr ⟨mem_univ _, hnone S hS⟩, hcard⟩, hnone, hanti⟩
  rw [classification_computation] at h
  obtain ⟨e, _, he⟩ := mem_biUnion.mp h
  obtain ⟨P,hP,hEq⟩ := mem_image.mp he
  exact ⟨e,P,hP,hEq⟩

end FourPatterns

namespace FourPatternIncidence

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

end FourPatternIncidence


open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private theorem nearby (l u t : ℤ) (hp : (u-l) % 2 = 0)
    (hl : l ≤ t) (hu : t ≤ u) :
    ∃ v, parityOK l u v ∧ t-1 ≤ v ∧ v ≤ t+1 := by
  refine ⟨l+2*((t-l+1)/2), ?_⟩
  unfold parityOK
  omega

private theorem singleton_lower (e r L H : ℤ) (hr : e ≤ r)
    (hLH : L ≤ H) (heL : e ≤ L)
    (t a b c d : ℝ) (ha : (L : ℝ) ≤ a)
    (hc : (e : ℝ) ≤ c) (hd : (e : ℝ) ≤ d)
    (s₁ : t ≤ a-b-c-d) (s₂ : t ≤ -a+b-c-d)
    (s₃ : t ≤ -a-b+c-d) :
    ∃ x y : ℤ, parityOK L H x ∧ parityOK e r y ∧
      t ≤ (x : ℝ) - 3*y ∧ t ≤ -(x : ℝ) - y := by
  have ht : t ≤ -(L : ℝ)-(e : ℝ) := by linarith
  have heL' : (e : ℝ) ≤ L := by exact_mod_cast heL
  refine ⟨L,e,⟨le_rfl, hLH, by simp⟩,⟨le_rfl,hr,by simp⟩,?_⟩
  constructor <;> linarith

private theorem complements (e r L H : ℤ) (hr : e ≤ r) (hp : (r-e) % 2 = 0)
    (hpX : (H-L) % 2 = 0) (hH : r ≤ H) (hLH : L ≤ H)
    (t a b c d : ℝ) (ha : (L : ℝ) ≤ a)
    (hb : b ≤ r) (hc : c ≤ r) (hd : d ≤ r)
    (s₁ : t ≤ -a+b+c+d) (s₂ : t ≤ a-b+c+d)
    :
    ∃ x y : ℤ, parityOK L H x ∧ parityOK e r y ∧
      t - 1 ≤ -(x : ℝ) + 3*y ∧ t - 1 ≤ (x : ℝ) + y := by
  have ht : t ≤ 2*(r : ℝ) := by linarith [s₁,s₂]
  have htL : t ≤ 3*(r : ℝ)-L := by linarith
  by_cases h : r < L
  · refine ⟨L,r,⟨le_rfl,hLH,by simp⟩,⟨hr,le_rfl,hp⟩,?_⟩
    have h' : (r : ℝ) < L := by exact_mod_cast h
    constructor <;> linarith
  obtain ⟨x,hx,hx₁,hx₂⟩ := nearby L H r hpX (by omega) hH
  refine ⟨x,r,hx,⟨hr,le_rfl,hp⟩,?_⟩
  have h₁ : (r : ℝ)-1 ≤ x := by exact_mod_cast hx₁
  have h₂ : (x : ℝ) ≤ (r : ℝ)+1 := by exact_mod_cast hx₂
  constructor <;> linarith

private theorem triangle_leaf (e r L H : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hLH : L ≤ H) (heL : e ≤ L)
    (t a b c d : ℝ) (hb : (L : ℝ) ≤ b)
    (s₁ : t ≤ -a-b+c+d) (s₄ : t ≤ a-b-c-d) :
    ∃ x : ℤ, parityOK e r x ∧ parityOK L H L ∧ parityOK e r e ∧
      t - 1 ≤ -(x : ℝ) - L + 2*e ∧ t - 1 ≤ -(x : ℝ) + L ∧
      t - 1 ≤ (x : ℝ) - L - 2*e := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := nearby e r (2*e) hp (by omega) hr
  have ht : t ≤ -(L : ℝ) := by linarith [hb,s₁,s₄]
  have h₁ : 2*(e : ℝ)-1 ≤ x := by exact_mod_cast hx₁
  have h₂ : (x : ℝ) ≤ 2*(e : ℝ)+1 := by exact_mod_cast hx₂
  have h₃ : (e : ℝ) ≤ L := by exact_mod_cast heL
  exact ⟨x,hx,⟨le_rfl,hLH,by simp⟩,⟨le_rfl,by omega,by simp⟩,by linarith,by linarith,by linarith⟩

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private def RowScore (S : Finset (Fin 4)) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (if i ∈ S then (1 : ℝ) else -1) * x i

private def GoodGrid (r : ℕ) (n : Fin 4 → ℕ) (z : Fin 4 → ℤ) : Prop :=
  ∀ i, parityOK (n i * (r%2 : ℕ)) (n i * (r : ℤ)) (z i)

private def Bounds (r : ℕ) (n : Fin 4 → ℕ) (x : Fin 4 → ℝ) : Prop :=
  ∀ i, (((n i : ℤ) * (r%2 : ℕ) : ℤ) : ℝ) ≤ x i ∧ x i ≤ ((n i : ℤ)*(r : ℤ) : ℤ)

private def SharpCase (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) : Prop :=
  R = FourPatterns.starAndTriple ∧ r % 2 = 1 ∧ (∀ i, 2*n i ≤ r) ∧
    (r/2)%2 ≠ (∑ i, n i)%2

private theorem sharp_perm (r : ℕ) (n : Fin 4 → ℕ) (p : Equiv.Perm (Fin 4))
    (h : ¬ SharpCase r n FourPatterns.starAndTriple) :
    ¬ SharpCase r (n ∘ p) FourPatterns.starAndTriple := by
  rintro ⟨_,hr,hn,hp⟩
  apply h
  refine ⟨rfl,hr,fun i => ?_,?_⟩
  · simpa using hn (p.symm i)
  · simpa [Equiv.sum_comp p n] using hp

private def Roundable (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) : Prop :=
  ∀ t : ℝ, ∀ x, Bounds r n x → (∀ S ∈ R, t ≤ RowScore S x) →
    ∃ z, GoodGrid r n z ∧ ∀ S ∈ R, t - 1 ≤ RowScore S (fun i => z i)

private theorem symmetric (R : FourPatterns.Rows) (p : Equiv.Perm (Fin 4))
    (hp : FourPatterns.liftRows p R = R) (r : ℕ) (n : Fin 4 → ℕ)
    (h : Roundable r (n ∘ p) R) : Roundable r n R := by
  intro t x hx hs
  have hscore (S : Finset (Fin 4)) (v : Fin 4 → ℝ) :
      RowScore S (v ∘ p) = RowScore (S.image p) v := by
    unfold RowScore
    rw [← Equiv.sum_comp p (fun i => (if i ∈ S.image p then (1 : ℝ) else -1) * v i)]
    simp [mem_image, p.injective.eq_iff]
  obtain ⟨z,hz,hzrows⟩ := h t (x ∘ p) (fun i => hx (p i)) (by
    intro S hS
    rw [hscore]
    apply hs
    rw [← hp]
    exact mem_image_of_mem _ hS)
  refine ⟨z ∘ p.symm, fun i => ?_, fun S hS => ?_⟩
  · simpa [Function.comp_def] using hz (p.symm i)
  · rw [← hp] at hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [← hscore]
    simpa [Function.comp_def] using hzrows U hU

private theorem grid_small (r : ℕ) (hr : r < 2) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) :
    Roundable r n R := by
  intro t x hx hs
  have h : r%2 = r := by omega
  let z (i : Fin 4) : ℤ := n i * (r : ℤ)
  refine ⟨z,fun i => ?_,fun S hS => ?_⟩
  · simp [parityOK,z,h]
  · have heq : (fun i => (z i : ℝ)) = x := by
      funext i
      have hi := hx i
      rw [h] at hi
      exact le_antisymm hi.1 hi.2
    rw [heq]
    linarith [hs S hS]

private theorem row_expr (S : Finset (Fin 4)) (v : Fin 4 → ℝ) :
    RowScore S v =
      (if 0 ∈ S then v 0 else -v 0) + (if 1 ∈ S then v 1 else -v 1) +
      (if 2 ∈ S then v 2 else -v 2) + (if 3 ∈ S then v 3 else -v 3) := by
  simp only [RowScore, Fin.sum_univ_four, ite_mul, one_mul, neg_one_mul]

private theorem endpoints (r k : ℕ) (hk : 0 < k) :
    (r%2 : ℕ) ≤ k * (r%2) ∧ r ≤ k*r ∧
      (k : ℤ) * (r%2 : ℕ) ≤ k * (r : ℤ) ∧
      ((k : ℤ) * (r : ℤ) - k * (r%2 : ℕ)) % 2 = 0 := by
  refine ⟨Nat.le_mul_of_pos_left _ hk, Nat.le_mul_of_pos_left _ hk, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  · rw [span k r]
    omega

private theorem round_singletons (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 0) (h1 : n 1 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.singletonRows := by
  intro t x hx hs
  obtain ⟨hL,_,hLH,_⟩ := endpoints r (n 0) hn
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h1,h2,h3, Nat.cast_one, one_mul] at h₁ h₂ h₃
  have a := hs {0} (by decide)
  have b := hs {1} (by decide)
  have c := hs {2} (by decide)
  have d := hs {3} (by decide)
  simp only [row_expr] at a b c d
  norm_num at a b c d
  obtain ⟨u,v,hu,hv,hx₀,hx₁⟩ := singleton_lower (r%2) r ((n 0 : ℤ) * (r%2 : ℕ))
    (n 0 * (r : ℤ)) (by omega) hLH (by exact_mod_cast hL)
    t (x 0) (x 1) (x 2) (x 3) h₀.1 h₂.1 h₃.1 (by linarith) (by linarith) (by linarith)
  refine ⟨![u,v,v,v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,h3,Int.natCast_emod] at hu hv ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.singletonRows, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private theorem star_round_leaf (e r L H : ℤ) (he : e = r % 2) (hr : 2 ≤ r)
    (hL : e ≤ L) (hH : r ≤ H) (hLH : L ≤ H) (hpX : (H-L) % 2 = 0)
    (hZero : e = 0 → L = 0)
    (hNo : ¬ (r % 2 = 1 ∧ 2*L ≤ r ∧ (r/2)%2 ≠ (L+3)%2))
    (t a b c d : ℝ) (ha : a ≤ r) (hb : (L : ℝ) ≤ b)
    (s₁ : t ≤ a+b-c-d) (s₂ : t ≤ a-b+c-d) (s₃ : t ≤ a-b-c+d)
    (s₄ : t ≤ -a+b+c+d) :
    ∃ x y : ℤ, parityOK L H x ∧ parityOK e r y ∧ parityOK e r r ∧
      t - 1 ≤ (r : ℝ)+x-2*y ∧
      t - 1 ≤ (r : ℝ)-x ∧ t - 1 ≤ -(r : ℝ)+x+2*y := by
  have hp : (r-e) % 2 = 0 := by omega
  have h2e : 2*e ≤ r := by omega
  have ht : 2*t ≤ (r : ℝ) := by linarith
  have htL : t ≤ (r : ℝ)-L := by linarith [s₂,s₃]
  have hrgrid : parityOK e r r := ⟨by omega, le_rfl, hp⟩
  have hegrid : parityOK e r e := ⟨le_rfl, by omega, by simp⟩
  have hLgrid : parityOK L H L := ⟨le_rfl, hLH, by simp⟩
  by_cases h : r-e ≤ L
  · have h' : (r : ℝ)-e ≤ L := by exact_mod_cast h
    have he' : 0 ≤ (e : ℝ) := by exact_mod_cast (show 0 ≤ e by omega)
    have h2e' : 2*(e : ℝ) ≤ r := by exact_mod_cast h2e
    exact ⟨L,e,hLgrid,hegrid,hrgrid,by linarith,by linarith,by linarith⟩
  by_cases hlarge : r < 2*L
  · let y := e+2*((r-L-e+1)/2)
    have hy : parityOK e r y := by unfold y parityOK; omega
    have hyl : r-L ≤ y := by dsimp [y]; omega
    have hyu : y ≤ L := by dsimp [y]; omega
    have hyl' : (r : ℝ)-L ≤ y := by exact_mod_cast hyl
    have hyu' : (y : ℝ) ≤ L := by exact_mod_cast hyu
    exact ⟨L,y,hLgrid,hy,hrgrid,by linarith,by linarith,by linarith⟩
  by_cases hpar : (L-e) % 2 = 0
  · let y := e + 2*((r-2*e+3)/4)
    have hy : parityOK e r y := by unfold y parityOK; omega
    have hyx : parityOK L H y := by unfold parityOK at hy ⊢; omega
    have hlo' : (r : ℝ) ≤ 2*(y : ℝ) := by exact_mod_cast (show r ≤ 2*y by unfold y; omega)
    have hhi' : 2*(y : ℝ) ≤ (r : ℝ)+2 := by exact_mod_cast (show 2*y ≤ r+2 by unfold y; omega)
    exact ⟨y,y,hyx,hy,hrgrid,by linarith,by linarith,by linarith⟩
  · have hodd : r % 2 = 1 := by
      by_contra h
      have hL₀ := hZero (by omega)
      omega
    let y := (r-1)/2
    have hy : parityOK e r y := by unfold y parityOK; omega
    have hx : parityOK L H (r-y) := by unfold y parityOK; omega
    have hyErr : 2*(y : ℝ) = (r : ℝ)-1 := by exact_mod_cast (show 2*y=r-1 by unfold y; omega)
    refine ⟨r-y,y,hx,hy,hrgrid,?_,?_,?_⟩ <;> push_cast <;> linarith

/-- Balance the two singleton coordinates around the sum of the end groups.
Their difference can be kept within two while the sum is within one. -/
private theorem tail_outer (e r A B C D : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hC : e ≤ C)
    (hAB : A ≤ B) (hCD : C ≤ D) (hB : r ≤ B)
    (hpX : (B-A) % 2 = 0)
    (t a b c d : ℝ) (ha : (A : ℝ) ≤ a)
    (hb : b ≤ r) (hc : c ≤ r) (hd : (C : ℝ) ≤ d)
    (s₁ : t ≤ a+b-c-d)
    (s₃ : t ≤ -a+b+c-d) (s₄ : t ≤ a-b-c+d) :
    ∃ x y z : ℤ, parityOK A B x ∧ parityOK e r y ∧ parityOK e r z ∧
      parityOK C D C ∧
      t - 1 ≤ (x : ℝ)+y-z-C ∧ t - 1 ≤ (x : ℝ)-y+z-C ∧
      t - 1 ≤ -(x : ℝ)+y+z-C ∧ t - 1 ≤ (x : ℝ)-y-z+C := by
  have hzero : t ≤ 0 := by linarith [s₃,s₄]
  have hcatch : t ≤ (r : ℝ)-C := by linarith [s₁,s₃]
  have hlower : t ≤ 2*(r : ℝ)-A-C := by linarith
  have hce : parityOK C D C := ⟨le_rfl,hCD,by simp⟩
  have hrr : parityOK e r r := ⟨by omega,le_rfl,hp⟩
  by_cases h : r ≤ A ∧ 2*r < A+C
  · have h₁ : (r : ℝ) ≤ A := by exact_mod_cast h.1
    have h₂ : 2*(r : ℝ) < (A : ℝ)+C := by exact_mod_cast h.2
    exact ⟨A,r,r,⟨le_rfl,hAB,by simp⟩,hrr,hrr,hce,by linarith,by linarith,
      by linarith,by linarith⟩
  by_cases h' : r ≤ C ∧ A ≤ r
  · obtain ⟨x,hx,hx₁,hx₂⟩ := nearby A B r hpX h'.2 hB
    have h₁ : (r : ℝ)-1 ≤ x := by exact_mod_cast hx₁
    have h₂ : (x : ℝ) ≤ (r : ℝ)+1 := by exact_mod_cast hx₂
    have h₃ : (r : ℝ) ≤ C := by exact_mod_cast h'.1
    exact ⟨x,r,r,hx,hrr,hrr,hce,by linarith,by linarith,by linarith,by linarith⟩
  have hx : ∃ x, parityOK A B x ∧ C+1 ≤ x ∧ x+C ≤ 2*r := by
    by_cases hAC : C < A
    · exact ⟨A,⟨le_rfl,hAB,by simp⟩,by omega,by omega⟩
    · refine ⟨A+2*((C+2-A)/2), ?_⟩
      unfold parityOK
      omega
  obtain ⟨x,hx,hxc,hxr⟩ := hx
  let y := e+2*((x+C-2*e+1)/4)
  let z := e+2*((x+C-2*e+3)/4)
  have hy : parityOK e r y := by unfold y parityOK; omega
  have hz : parityOK e r z := by unfold z parityOK; omega
  have hsum : x+C-1 ≤ y+z ∧ y+z ≤ x+C+1 := by dsimp [y,z]; omega
  have hgap : y ≤ z ∧ z ≤ y+2 := by dsimp [y,z]; omega
  have h₁ : (C : ℝ)+1 ≤ x := by exact_mod_cast hxc
  have h₂ : (x : ℝ)+C-1 ≤ (y : ℝ)+z := by exact_mod_cast hsum.1
  have h₃ : (y : ℝ)+z ≤ (x : ℝ)+C+1 := by exact_mod_cast hsum.2
  have h₄ : (y : ℝ) ≤ z := by exact_mod_cast hgap.1
  have h₅ : (z : ℝ) ≤ (y : ℝ)+2 := by exact_mod_cast hgap.2
  exact ⟨x,y,z,hx,hy,hz,hce,by linarith,by linarith,by linarith,by linarith⟩

private theorem tail_inner (e r L H : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hL : e ≤ L) (hLH : L ≤ H)
    (t a b c d : ℝ) (ha : a ≤ r) (hb : (L : ℝ) ≤ b)
    (s₂ : t ≤ a-b+c-d) (s₃ : t ≤ -a+b+c-d) (s₄ : t ≤ a-b-c+d) :
    ∃ z : ℤ, parityOK e r z ∧ parityOK L H L ∧ parityOK e r r ∧ parityOK e r e ∧
      t - 1 ≤ (r : ℝ)+L-z-e ∧ t - 1 ≤ (r : ℝ)-L+z-e ∧
      t - 1 ≤ -(r : ℝ)+L+z-e ∧ t - 1 ≤ (r : ℝ)-L-z+e := by
  have hzero : t ≤ 0 := by linarith [s₃,s₄]
  have ht : t ≤ (r : ℝ)-L := by linarith [s₂,s₄]
  have hLgrid : parityOK L H L := ⟨le_rfl,hLH,by simp⟩
  have hrr : parityOK e r r := ⟨by omega,le_rfl,hp⟩
  have hee : parityOK e r e := ⟨le_rfl,by omega,by simp⟩
  have hL' : (e : ℝ) ≤ L := by exact_mod_cast hL
  by_cases h : r < L
  · have h₁ : (r : ℝ) < L := by exact_mod_cast h
    have h₂ : (e : ℝ) ≤ r := by exact_mod_cast (show e ≤ r by omega)
    exact ⟨e,hee,hLgrid,hrr,hee,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨z,hz,hz₁,hz₂⟩ := nearby e r (r+e-L) hp (by omega) (by omega)
  have h₁ : (r : ℝ)+e-L-1 ≤ z := by exact_mod_cast hz₁
  have h₂ : (z : ℝ) ≤ (r : ℝ)+e-L+1 := by exact_mod_cast hz₂
  have h₃ : (e : ℝ) ≤ z := by exact_mod_cast hz.1
  exact ⟨z,hz,hLgrid,hrr,hee,by linarith,by linarith,by linarith,by linarith⟩


private theorem round_complements (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 0) (h1 : n 1 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.tripleRows := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 0 * e
  let H : ℤ := n 0 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 0) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h1,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {1,2,3} (by decide)
  have s1 := hs {0,2,3} (by decide)
  have s2 := hs {0,1,3} (by decide)
  have s3 := hs {0,1,2} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨u,v,hu,hv,hx₀,hx₁⟩ := complements e r L H (by omega) (by omega) hpX hH hLH
    t (x 0) (x 1) (x 2) (x 3) h₀.1 h₁.2 h₂.2 h₃.2 (by linarith) (by linarith)
  refine ⟨![u,v,v,v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,h3,Int.natCast_emod,e,L,H] at hu hv ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.tripleRows, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_triangle_leaf (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.triangleAndSingleton := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 1 * e
  let H : ℤ := n 1 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h0,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {2,3} (by decide)
  have s1 := hs {1,3} (by decide)
  have s2 := hs {1,2} (by decide)
  have s3 := hs {0} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨u,hu,hLgrid,hegrid,hx₀,hx₁,hx₂⟩ := triangle_leaf e r L H (by omega) (by omega) (by omega) hLH hL
    t (x 0) (x 1) (x 2) (x 3) h₁.1 (by linarith) (by linarith)
  refine ⟨![u,L,e,e], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0,h2,h3,Int.natCast_emod,e,L,H] at hu hLgrid hegrid ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndSingleton, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_star_round_leaf (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1)
    (hNo : ¬ SharpCase r n FourPatterns.starAndTriple) :
    Roundable r n FourPatterns.starAndTriple := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 1 * e
  let H : ℤ := n 1 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h0,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {0,1} (by decide)
  have s1 := hs {0,2} (by decide)
  have s2 := hs {0,3} (by decide)
  have s3 := hs {1,2,3} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  have hFail : ¬ ( (r:ℤ) % 2 = 1 ∧ 2*L ≤ r ∧ ((r:ℤ)/2)%2 ≠ (L+3)%2) := by
    rintro ⟨hodd,hsize,hpar⟩
    have hr' : r%2 = 1 := by omega
    simp only [L,e,hr',Nat.cast_one,mul_one] at hsize hpar
    apply hNo
    refine ⟨rfl,hr',fun i => ?_,?_⟩
    · fin_cases i <;> simp [h0,h2,h3] <;> omega
    · rw [Fin.sum_univ_four,h0,h2,h3]
      omega
  obtain ⟨u,v,hu,hv,hrgrid,hx₀,hx₁,hx₂⟩ := star_round_leaf e r L H (by omega) (by omega) hL hH hLH hpX (by intro h; simp [L,h]) hFail
    t (x 0) (x 1) (x 2) (x 3) h₀.2 h₁.1 (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨![r,u,v,v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0,h2,h3,Int.natCast_emod,e,L,H] at hu hv hrgrid ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.starAndTriple, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_tail_inner (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.triangleAndTail := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 1 * e
  let H : ℤ := n 1 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h0,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {0,2} (by decide)
  have s1 := hs {1,2} (by decide)
  have s2 := hs {0,3} (by decide)
  norm_num [row_expr] at s0 s1 s2
  obtain ⟨u,hu,hLgrid,hrgrid,hegrid,hx₀,hx₁,hx₂,hx₃⟩ := tail_inner e r L H (by omega) (by omega) (by omega) hL hLH
    t (x 0) (x 1) (x 2) (x 3) h₀.2 h₁.1 (by linarith) (by linarith) (by linarith)
  refine ⟨![r,L,u,e], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0,h2,h3,Int.natCast_emod,e,L,H] at hu hLgrid hrgrid hegrid ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndTail, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_tail_outer (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn0 : 0 < n 0) (hn3 : 0 < n 3) (h1 : n 1 = 1) (h2 : n 2 = 1) :
    Roundable r n FourPatterns.triangleAndTail := by
  intro t x hx hs
  let e : ℤ := (r%2 : ℕ)
  let A : ℤ := n 0 * e
  let B : ℤ := n 0 * (r : ℤ)
  let C : ℤ := n 3 * e
  let D : ℤ := n 3 * (r : ℤ)
  obtain ⟨_,hB₀,hAB,hpX⟩ := endpoints r (n 0) hn0
  obtain ⟨hC₀,_,hCD,_⟩ := endpoints r (n 3) hn3
  have hC : e ≤ C := by dsimp only [e,C]; exact_mod_cast hC₀
  have hB : (r : ℤ) ≤ B := by dsimp only [B]; exact_mod_cast hB₀
  have h₁ := hx 1
  have h₂ := hx 2
  simp only [h1,h2,Nat.cast_one,one_mul] at h₁ h₂
  have s0 := hs {0,1} (by decide)
  have s1 := hs {0,2} (by decide)
  have s2 := hs {1,2} (by decide)
  have s3 := hs {0,3} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨a,b,c,ha,hb,hc,hd,hx₀,hx₁,hx₂,hx₃⟩ := tail_outer e r A B C D
    (by omega) (by omega) (by omega) hC hAB hCD hB hpX t (x 0) (x 1) (x 2) (x 3)
    (hx 0).1 h₁.2 h₂.2 (hx 3).1 (by linarith) (by linarith) (by linarith)
  refine ⟨![a,b,c,C], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,Int.natCast_emod,e,A,B,C,D] at ha hb hc hd ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndTail, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private def Comparable (R : FourPatterns.Rows) (i j : Fin 4) : Prop :=
  (∀ S ∈ R, i ∈ S → j ∈ S) ∨ (∀ S ∈ R, j ∈ S → i ∈ S)

private instance (R : FourPatterns.Rows) (i j : Fin 4) : Decidable (Comparable R i j) := by
  unfold Comparable
  infer_instance

private def Allowed (R : FourPatterns.Rows) (L : Finset (Fin 4)) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, Comparable R i j

private instance (R : FourPatterns.Rows) (L : Finset (Fin 4)) : Decidable (Allowed R L) := by
  unfold Allowed
  infer_instance

private theorem allowed_plain (L : Finset (Fin 4))
    (h : Allowed FourPatterns.singletonRows L ∨ Allowed FourPatterns.tripleRows L) :
    ∃ i, L ⊆ {i} := by
  revert L
  decide

private theorem allowed_star (L : Finset (Fin 4))
    (h : Allowed FourPatterns.starAndTriple L ∨ Allowed FourPatterns.triangleAndSingleton L) :
    L ⊆ {0} ∨ L ⊆ {1} ∨ L ⊆ {2} ∨ L ⊆ {3} := by
  revert L
  decide

private theorem allowed_tail (L : Finset (Fin 4))
    (h : Allowed FourPatterns.triangleAndTail L) :
    L ⊆ {0,3} ∨ L ⊆ {1} ∨ L ⊆ {2} := by
  revert L
  decide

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

/-- Only comparable incidence columns may repeat. The five representatives
therefore need a single exceptional group, except for the two ends of the tail. -/
private theorem round_classified (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows)
    (hn : ∀ i, 0 < n i) (hAllowed : Allowed R (univ.filter (fun i => 1 < n i)))
    (hR : R = FourPatterns.singletonRows ∨ R = FourPatterns.triangleAndSingleton ∨
      R = FourPatterns.triangleAndTail ∨ R = FourPatterns.starAndTriple ∨ R = FourPatterns.tripleRows)
    (hTriangle : R = FourPatterns.triangleAndSingleton → n 0 ≤ 1)
    (hStar : R = FourPatterns.starAndTriple → n 0 ≤ 1)
    (hNo : ¬ SharpCase r n R) :
    Roundable r n R := by
  by_cases hsmall : r < 2
  · exact grid_small r hsmall n R
  have hr : 2 ≤ r := by omega
  let L := univ.filter (fun i => 1 < n i)
  have single (i : Fin 4) (hi : i ∉ L) : n i = 1 := by
    simp [L] at hi
    exact le_antisymm hi (hn i)
  rcases hR with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨i,hi⟩ := allowed_plain L (Or.inl hAllowed)
    refine symmetric _ (Equiv.swap 0 i) ((by decide : ∀ j, FourPatterns.liftRows
      (Equiv.swap 0 j) FourPatterns.singletonRows = FourPatterns.singletonRows) i) r n ?_
    apply round_singletons r hr (n ∘ Equiv.swap 0 i) (hn (Equiv.swap 0 i 0))
    all_goals apply single
    all_goals intro h
    all_goals have hm := mem_singleton.mp (hi h)
    all_goals have hswap := (Equiv.swap 0 i).injective (hm.trans (Equiv.swap_apply_left 0 i).symm)
    all_goals norm_num at hswap
  · rcases allowed_star L (Or.inr hAllowed) with h|h|h|h
    · exact round_triangle_leaf r hr n (hn 1) (by exact le_antisymm (hTriangle rfl) (hn 0))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · exact round_triangle_leaf r hr n (hn 1) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · refine symmetric _ (Equiv.swap 1 2) (by decide) r n ?_
      apply round_triangle_leaf r hr (n ∘ Equiv.swap 1 2) (hn (Equiv.swap 1 2 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
    · refine symmetric _ (Equiv.swap 1 3) (by decide) r n ?_
      apply round_triangle_leaf r hr (n ∘ Equiv.swap 1 3) (hn (Equiv.swap 1 3 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
  · rcases allowed_tail L hAllowed with h|h|h
    · exact round_tail_outer r hr n (hn 0) (hn 3) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a))
    · exact round_tail_inner r hr n (hn 1) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · refine symmetric _ (Equiv.swap 1 2) (by decide) r n ?_
      apply round_tail_inner r hr (n ∘ Equiv.swap 1 2) (hn (Equiv.swap 1 2 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
  · rcases allowed_star L (Or.inl hAllowed) with h|h|h|h
    · exact round_star_round_leaf r hr n (hn 1) (by exact le_antisymm (hStar rfl) (hn 0))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a)) hNo
    · exact round_star_round_leaf r hr n (hn 1) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a)) hNo
    · refine symmetric _ (Equiv.swap 1 2) (by decide) r n ?_
      apply round_star_round_leaf r hr (n ∘ Equiv.swap 1 2) (hn (Equiv.swap 1 2 1)) _ _ _ (sharp_perm r n (Equiv.swap 1 2) hNo)
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
    · refine symmetric _ (Equiv.swap 1 3) (by decide) r n ?_
      apply round_star_round_leaf r hr (n ∘ Equiv.swap 1 3) (hn (Equiv.swap 1 3 1)) _ _ _ (sharp_perm r n (Equiv.swap 1 3) hNo)
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
  · obtain ⟨i,hi⟩ := allowed_plain L (Or.inr hAllowed)
    refine symmetric _ (Equiv.swap 0 i) ((by decide : ∀ j, FourPatterns.liftRows
      (Equiv.swap 0 j) FourPatterns.tripleRows = FourPatterns.tripleRows) i) r n ?_
    apply round_complements r hr (n ∘ Equiv.swap 0 i) (hn (Equiv.swap 0 i 0))
    all_goals apply single
    all_goals intro h
    all_goals have hm := mem_singleton.mp (hi h)
    all_goals have hswap := (Equiv.swap 0 i).injective (hm.trans (Equiv.swap_apply_left 0 i).symm)
    all_goals norm_num at hswap

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

/-- Transport one common legal vector from the labelled groups to the original
mixed-pattern type. No assumption on the relative order of the gaps is needed. -/
private theorem weighted_rounding {k : ℕ} (w : Fin k → ℤ) (q : ℤ) (r : ℕ)
    (M : Finset (Finset (Fin k))) (hfour : M.card = 4) (hbound : (mixed M).card ≤ 4)
    (hsub : M ⊆ (thresholdSigns w q).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (hw : ∀ i, 0 ≤ w i)
    (hNo : ∀ e : mixed M ≃ Fin 4,
      ¬ SharpCase r (fun i => (axesAt M (e.symm i).val).card)
        (M.image (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding)))
    (t : ℝ) (x : mixed M → ℝ)
    (hx : ∀ i, (low M r i.val : ℝ) ≤ x i ∧ x i ≤ high M r i.val)
    (hs : ∀ S ∈ M, t ≤ ∑ i, (coefficient S i.val : ℝ) * x i) :
    ∃ z : mixed M → ℤ, (∀ i, parityOK (low M r i.val) (high M r i.val) (z i)) ∧
      ∀ S ∈ M, t - 1 ≤ ∑ i, (coefficient S i.val : ℝ) * (z i : ℝ) := by
  obtain ⟨e,hR⟩ := FourPatternIncidence.classified_threshold_rows w q M hfour hbound hsub hgen hanti
  obtain ⟨hn,hAllow⟩ := permitted_repeat w q M hsub hgen hanti e
  let n (i : Fin 4) := (axesAt M (e.symm i).val).card
  let R := M.image (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding)
  have hround := round_classified r n R hn hAllow hR
    (FourPatternIncidence.central_size_in_triangle w q hw M e hsub hgen)
    (FourPatternIncidence.central_size_in_star w q hw M e hsub hgen) (hNo e)
  have read (S : Finset (Fin k)) (v : Fin 4 → ℝ) :
      RowScore ((FourPatternIncidence.rowOf M S).map e.toEmbedding) v =
        ∑ i, (coefficient S i.val : ℝ) * v (e i) := by
    unfold RowScore
    rw [← Equiv.sum_comp e (fun i => (if i ∈ (FourPatternIncidence.rowOf M S).map e.toEmbedding
      then (1 : ℝ) else -1) * v i)]
    simp [coefficient,FourPatternIncidence.rowOf]
  obtain ⟨z,hz,hrows⟩ := hround t (x ∘ e.symm) (fun i => hx (e.symm i)) (by
    intro S hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [read]
    simpa using hs U hU)
  refine ⟨z ∘ e,fun i => ?_,fun S hS => ?_⟩
  · simpa [n,low,high] using hz (e i)
  · have hrow := hrows _ (mem_image_of_mem (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding) hS)
    rw [read] at hrow
    exact hrow

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private theorem star_point (r : ℕ) (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (h : SharpCase r n FourPatterns.starAndTriple) :
    ∃ x, Bounds r n x ∧ ∀ S ∈ FourPatterns.starAndTriple, (r:ℝ)/2 ≤ RowScore S x := by
  let x (i : Fin 4) : ℝ := if i = 0 then r else (r:ℝ)/2
  refine ⟨x, fun i => ?_, fun S hs => ?_⟩
  · have hL : 2*(n i : ℝ) ≤ r := by exact_mod_cast h.2.2.1 i
    have hU : (r:ℝ) ≤ n i * (r:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left r (hn i)
    have hR : (0:ℝ) ≤ r := by positivity
    simp only [x,h.2.1,Nat.cast_one,mul_one,Int.cast_natCast,Int.cast_mul]
    split <;> constructor <;> linarith
  · simp only [FourPatterns.starAndTriple, mem_insert, mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> norm_num [row_expr,x]; all_goals linarith

private theorem star_grid_upper (r : ℕ) (n : Fin 4 → ℕ) (hc : n 0 = 1)
    (h : SharpCase r n FourPatterns.starAndTriple)
    (z : Fin 4 → ℤ) (hz : GoodGrid r n z)
    (p : ℤ) (hs : ∀ S ∈ FourPatterns.starAndTriple, (p:ℝ) ≤ RowScore S (fun i => z i)) :
    (p:ℝ) ≤ (r:ℝ)/2-3/2 := by
  have s₁ := hs {0,1} (by decide)
  have s₂ := hs {0,2} (by decide)
  have s₃ := hs {0,3} (by decide)
  have s₄ := hs {1,2,3} (by decide)
  norm_num [row_expr] at s₁ s₂ s₃ s₄
  have hs₁ : p ≤ z 0 + z 1 - z 2 - z 3 := by
    exact_mod_cast (show (p:ℝ) ≤ (z 0:ℝ)+z 1-z 2-z 3 by linarith)
  have hs₂ : p ≤ z 0 - z 1 + z 2 - z 3 := by
    exact_mod_cast (show (p:ℝ) ≤ (z 0:ℝ)-z 1+z 2-z 3 by linarith)
  have hs₃ : p ≤ z 0 - z 1 - z 2 + z 3 := by
    exact_mod_cast (show (p:ℝ) ≤ (z 0:ℝ)-z 1-z 2+z 3 by linarith)
  have hs₄ : p ≤ -z 0 + z 1 + z 2 + z 3 := by
    exact_mod_cast (show (p:ℝ) ≤ -(z 0:ℝ)+z 1+z 2+z 3 by linarith)
  have hz₀ := hz 0
  have hz₁ := hz 1
  have hz₂ := hz 2
  have hz₃ := hz 3
  simp only [parityOK,h.2.1, Nat.cast_one, mul_one] at hz₀ hz₁ hz₂ hz₃
  have hpar := h.2.2.2
  rw [Fin.sum_univ_four] at hpar
  have hpar' : ((r:ℤ)/2)%2 ≠ ((n 0:ℤ)+n 1+n 2+n 3)%2 := by exact_mod_cast hpar
  have hHigh : z 0 ≤ r := by simpa [hc] using hz₀.2.1
  have ho := h.2.1
  have h₂r : 2*p ≤ (r:ℤ) := by omega
  have hceil' : 2*p ≤ (r:ℤ)-3 := by
    by_contra! hbad
    have ho' : (r:ℤ) % 2 = 1 := by exact_mod_cast ho
    have heq : p = (r:ℤ)/2 := by omega
    have hparP : p%2 ≠ ((n 0:ℤ)+n 1+n 2+n 3)%2 := by rwa [heq]
    rcases hz₀ with ⟨_,_,hZ0⟩
    rcases hz₁ with ⟨_,_,hZ1⟩
    rcases hz₂ with ⟨_,_,hZ2⟩
    rcases hz₃ with ⟨_,_,hZ3⟩
    have h₁ : p+1 ≤ z 0 + z 1 - z 2 - z 3 := by omega
    have h₂ : p+1 ≤ z 0 - z 1 + z 2 - z 3 := by omega
    have h₃ : p+1 ≤ z 0 - z 1 - z 2 + z 3 := by omega
    have h₄ : p+1 ≤ -z 0 + z 1 + z 2 + z 3 := by omega
    omega
  have hR : 2*(p:ℝ) ≤ (r:ℝ)-3 := by exact_mod_cast hceil'
  linarith

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

/-- The reduced rows are three pairs sharing a center and the opposite triple.
At the given odd radius, every group contains at most half the radius many axes, and the combined
mixed multiplicity has parity opposite to the integer part of half the radius. -/
def starParityObstruction {k : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ) : Prop :=
  ∃ p : mixed M ≃ Fin 4, SharpCase r (fun i => (axesAt M (p.symm i).val).card)
    (M.image (fun S => (FourPatternIncidence.rowOf M S).map p.toEmbedding))

/-- A four-member threshold antichain with at most four mixed groups has four
groups and is reachable. The extreme optimum loses exactly three halves in the
star parity case and at most one otherwise. Small radii and even radii with a
separating pair give equality with the original grid. -/
theorem rectangle_four_patterns {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k)))
    (hm : M.card = 4) (hb : (mixed M).card ≤ 4)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    let sharp := starParityObstruction M r
    (mixed M).card = 4 ∧ (bilateralAxes L R).card < D ∧ ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
        x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + 3/2 ∧
        (x none = (gridLevel (signFamily L R D) hS r : ℝ) + 3/2 ↔ sharp) ∧
        (¬ sharp → x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + 1) ∧
        (r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) →
          x none = (gridLevel (signFamily L R D) hS r : ℝ)) := by
  classical
  intro T F hMF hgen a offset K sharp
  have hM : M.Nonempty := card_pos.mp (by omega)
  have hDist : (bilateralAxes L R).card < D := by
    have hEmpty : ¬ 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ (∅ : Finset (Fin k)), marginGap L R (e i)) - ∑ i, marginGap L R (e i) := by
      intro h
      obtain ⟨S,hS,hsub⟩ := hgen ∅ ((FourPatternIncidence.threshold_posSet _ _ _).mpr h)
      obtain ⟨U,hU,hne⟩ := exists_mem_ne (s := M) (by omega) S
      exact hne (hanti S hS U hU (hsub.trans (empty_subset _))).symm
    rw [sum_empty, mul_zero] at hEmpty
    have hGap : (∑ i, marginGap L R (e i)) =
        ∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i| := by
      calc
        _ = ∑ i : Axis L R, marginGap L R i := e.sum_comp (marginGap L R)
        _ = _ := sum_coe_sort (bilateralAxes L R) (fun i => |(L i : ℤ) - R i|)
    rw [hGap] at hEmpty
    have hStrict : -(∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i|) <
        2 * (D : ℤ) - baseCapacity L R := lt_of_not_ge (by simpa only [zero_sub] using hEmpty)
    have hIndicator (g : Fin d → ℤ) : (∑ i, if i ∈ bilateralAxes L R then g i else 0) =
        ∑ i ∈ bilateralAxes L R, g i := by
      rw [← sum_filter]
      congr 1
      ext i
      simp
    have hBase : (2 : ℤ) * (bilateralAxes L R).card ≤
        baseCapacity L R - ∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i| := by
      calc
        _ = ∑ i ∈ bilateralAxes L R, (2 : ℤ) := by simp [mul_comm]
        _ ≤ _ := by
          rw [← hIndicator (fun _ => 2), baseCapacity,
            ← hIndicator (fun i => |(L i : ℤ) - R i|), ← sum_sub_distrib]
          apply sum_le_sum
          intro i _
          by_cases hi : i ∈ bilateralAxes L R
          · have hm := mem_filter.mp hi
            simp only [hi, ite_true]
            rw [abs_eq_max_neg]
            have hLeft : 0 < L i := hm.2.1
            have hRight : 0 < R i := hm.2.2
            omega
          · simp only [hi, ite_false, sub_zero]
            positivity
    omega
  have hk := hDist.le
  obtain ⟨hS,x,hx,hmax,hgrid,hcoarse⟩ :=
    D5.S3.Combinatorics.Polycubes.FourRowParityFill.four_group_rounding L R D r e M
      hM hm.le hMF hgen
  refine ⟨FourPatternIncidence.mixed_card_eq_four M hm hb hanti,hDist,hS,x,hx,hmax,hgrid,?_⟩
  have hconst (S U : M) : offset S = offset U := by
    dsimp [offset]
    congr 1
    apply sum_congr rfl
    intro W hW
    have hWg := (mem_sdiff.mp hW).1
    have hWm := (mem_sdiff.mp hW).2
    by_cases hAll : W = M
    · simp [hAll,coefficient,S.property,U.property]
    · have hn : ¬ W.Nonempty := fun h => hWm (mem_filter.mpr ⟨hWg,h,hAll⟩)
      simp [not_nonempty_iff_eq_empty.mp hn,coefficient]
  let u : M := ⟨hM.choose,hM.choose_spec⟩
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hrows (S : Finset (Fin k)) (hS : S ∈ M) :
      x none - offset u ≤ ∑ i : mixed M, (coefficient S i.val : ℝ) * x (some i) := by
    have h := hbox.2 ⟨S,hS⟩
    change x none ≤ offset ⟨S,hS⟩ + ∑ i, (coefficient S i.val : ℝ) * x (some i) at h
    rw [hconst _ u] at h
    linarith
  have hw : ∀ i, 0 ≤ (marginGap L R ∘ e) i := fun i => abs_nonneg _
  have hOne (hno : ¬ sharp) :
      x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + 1 := by
    obtain ⟨z,hz,hzrows⟩ := weighted_rounding (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R) r M hm hb hMF hgen hanti hw (fun p hp => hno ⟨p,hp⟩) (x none - offset u)
      (fun i => x (some i)) (fun i => hbox.1 i) hrows
    obtain ⟨y, hy, hsum⟩ := extend_mixed M r z hz
    let scores := M.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    have hscores := hM.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    let p := scores.min' hscores
    have hle : p ≤ gridLevel (signFamily L R D) hS r := by
      apply (compressed_rectangle_scores L R D r e hS hk M p hMF hgen).2
      exact ⟨y, hy, fun S hSm => min'_le scores _ (mem_image_of_mem _ hSm)⟩
    obtain ⟨S,hSm,hSscore⟩ := mem_image.mp (min'_mem scores hscores)
    change (∑ W ∈ groups M, coefficient S W * y W) = p at hSscore
    have hbound := hzrows S hSm
    have hread : (p : ℝ) = offset u + ∑ i : mixed M, (coefficient S i.val : ℝ) * (z i : ℝ) := by
      rw [← hSscore, hsum S, add_comm, ← hconst ⟨S,hSm⟩ u]
      dsimp [offset]
      push_cast
      rfl
    have hcast : (p : ℝ) ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by exact_mod_cast hle
    linarith only [hbound,hcast,hread]

  have hExact (hSharp : sharp) :
      x none = (gridLevel (signFamily L R D) hS r : ℝ) + 3/2 := by
    obtain ⟨p,hp⟩ := hSharp
    let n (i : Fin 4) := (axesAt M (p.symm i).val).card
    let rows := M.image (fun S => (FourPatternIncidence.rowOf M S).map p.toEmbedding)
    have hp' : SharpCase r n rows := hp
    have hstar := hp'.1
    have hn := (permitted_repeat (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R) M hMF hgen hanti p).1
    have hc : n 0 = 1 := by
      have hsize := FourPatternIncidence.central_size_in_star (marginGap L R ∘ e)
        (2 * (D : ℤ) - baseCapacity L R) hw M p hMF hgen hstar
      exact le_antisymm hsize (hn 0)
    have read (S : Finset (Fin k)) (v : Fin 4 → ℝ) :
        RowScore ((FourPatternIncidence.rowOf M S).map p.toEmbedding) v =
          ∑ i, (coefficient S i.val : ℝ) * v (p i) := by
      unfold RowScore
      rw [← Equiv.sum_comp p (fun i => (if i ∈ (FourPatternIncidence.rowOf M S).map p.toEmbedding
        then (1 : ℝ) else -1) * v i)]
      simp [coefficient,FourPatternIncidence.rowOf]
    have hsharp : SharpCase r n FourPatterns.starAndTriple := hstar ▸ hp'
    obtain ⟨v,hv,hs⟩ := star_point r n hn hsharp
    let point : Option (mixed M) → ℝ := fun i => match i with
      | none => offset u + (r:ℝ)/2
      | some j => v (p j)
    have hpoint : point ∈ K := by
      refine ⟨fun i => ?_,fun S => ?_⟩
      · simpa [point,low,high,n] using hv (p i)
      · have hr : (FourPatternIncidence.rowOf M S.val).map p.toEmbedding ∈ rows :=
          mem_image_of_mem _ S.property
        rw [hstar] at hr
        have h := hs _ hr
        rw [read] at h
        change offset u + (r:ℝ)/2 ≤ offset S + ∑ i, (coefficient S.val i.val : ℝ) * v (p i)
        rw [hconst S u]
        exact add_le_add_right h _
    have hreal : offset u + (r:ℝ)/2 ≤ x none := hmax point hpoint
    let g := gridLevel (signFamily L R D) hS r
    obtain ⟨y,hy,hscores⟩ := (compressed_rectangle_scores L R D r e hS hk M g hMF hgen).mp le_rfl
    let z (i : mixed M) := y i.val
    have hz : ∀ i, parityOK (low M r i.val) (high M r i.val) (z i) :=
      fun i => hy _ (mem_filter.mp i.property).1
    have hz' : GoodGrid r n (z ∘ p.symm) := by
      intro i
      simpa [n,low,high] using hz (p.symm i)
    let c := ∑ W ∈ groups M \ mixed M, coefficient u.val W * fixedValue M r W
    have hgridUpper : ((g-c : ℤ):ℝ) ≤ (r:ℝ)/2-3/2 := by
      apply star_grid_upper r n hc hsharp (z ∘ p.symm) hz'
      intro S hS'
      rw [← hstar] at hS'
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hS'
      rw [read]
      have h := hscores U hU
      have hmixed : mixed M ⊆ groups M := filter_subset _ _
      change g ≤ ∑ W ∈ groups M, coefficient U W * y W at h
      rw [← sum_sdiff hmixed] at h
      have hfixed : ∑ W ∈ groups M \ mixed M, coefficient U W * y W ≤ c := by
        have hc' : ∑ W ∈ groups M \ mixed M, coefficient U W * fixedValue M r W = c :=
          Int.cast_injective (α := ℝ) (hconst ⟨U,hU⟩ u)
        rw [← hc']
        apply sum_le_sum
        intro W hW
        have hWg := (mem_sdiff.mp hW).1
        have hWm := (mem_sdiff.mp hW).2
        by_cases hAll : W = M
        · simpa [hAll,coefficient,hU,fixedValue] using (hy W hWg).2.1
        · have hn' : ¬ W.Nonempty := fun h => hWm (mem_filter.mpr ⟨hWg,h,hAll⟩)
          rw [fixedValue,ite_eq_right hAll]
          simpa [coefficient,not_nonempty_iff_eq_empty.mp hn'] using (hy W hWg).1
      have hle : g-c ≤ ∑ i : mixed M, coefficient U i.val * z i := by
        rw [sub_le_iff_le_add,add_comm]
        exact h.trans (add_le_add hfixed (sum_coe_sort (mixed M) (fun W => coefficient U W * y W)).symm.le)
      simpa [z] using (show (↑(g-c):ℝ) ≤ ∑ i : mixed M, (coefficient U i.val : ℝ) * z i by exact_mod_cast hle)
    have hOffset : (c:ℝ) = offset u := rfl
    push_cast at hgridUpper
    rw [hOffset] at hgridUpper
    change x none = (g:ℝ) + 3/2
    have hXR : x none ≤ offset u + (r:ℝ)/2 := by
      have hrow (S : Finset (Fin 4)) (hS' : S ∈ FourPatterns.starAndTriple) :
          x none - offset u ≤ RowScore S (fun i => x (some (p.symm i))) := by
        rw [← hstar] at hS'
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hS'
        rw [read]
        simpa using hrows U hU
      have s₁ := hrow {0,1} (by decide)
      have s₂ := hrow {0,2} (by decide)
      have s₃ := hrow {0,3} (by decide)
      have s₄ := hrow {1,2,3} (by decide)
      norm_num [row_expr] at s₁ s₂ s₃ s₄
      have h0 := (hbox.1 (p.symm 0)).2
      simp only [high, show (axesAt M (p.symm 0).val).card = n 0 from rfl,
        hc,Nat.cast_one,one_mul,Int.cast_natCast] at h0
      linarith
    have hCoarse : x none ≤ (g:ℝ)+2 := by
      refine hcoarse.trans (add_le_add_right ?_ _)
      norm_cast
      split_ifs <;> omega
    have hLow : (r:ℝ) + 2*(c:ℝ) - 4 ≤ 2*(g:ℝ) := by rw [hOffset]; linarith
    have hLowInt : (r:ℤ) + 2*c - 4 ≤ 2*g := by exact_mod_cast hLow
    have hLowInt' : (r:ℤ) + 2*c - 3 ≤ 2*g := by have ho := hsharp.2.1; omega
    have hLow' : (r:ℝ) + 2*(c:ℝ) - 3 ≤ 2*(g:ℝ) := by exact_mod_cast hLowInt'
    rw [hOffset] at hLow'
    linarith
  refine ⟨?_,⟨?_,hExact⟩,hOne,?_⟩
  · by_cases hs : sharp
    · exact (hExact hs).le
    · linarith [hOne hs]
  · intro heq
    by_contra hno
    linarith [hOne hno]
  · intro h
    have hzero : r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) ∨
        (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) := h.imp id Or.inl
    rw [if_pos hzero] at hcoarse
    exact le_antisymm (by simpa using hcoarse) hgrid

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill
