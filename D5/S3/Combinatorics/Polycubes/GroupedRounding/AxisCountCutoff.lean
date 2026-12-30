/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A valid physical cutoff descends when a bilateral axis is dropped. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import D5.S3.Combinatorics.Polycubes.MembershipParityFill

/-! A zero-weight axis that is absent from every cover row preserves the grouped floor gap. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.OneExceptionOptima

private def rowLift (k : ℕ) : Finset (Fin k) ↪ Finset (Fin (k+1)) :=
  ⟨Finset.map (Fin.succEmb k), Finset.map_injective _⟩

private def coverLift (k : ℕ) : Finset (Finset (Fin k)) ↪ Finset (Finset (Fin (k+1))) :=
  ⟨Finset.map (rowLift k), Finset.map_injective _⟩

private theorem lift_zero {k : ℕ} (S : Finset (Fin k)) : 0 ∉ rowLift k S := by
  change 0 ∉ S.map (Fin.succEmb k)
  simp [Fin.succEmb, Fin.succ_ne_zero]

private theorem lift_succ {k : ℕ} (S : Finset (Fin k)) (a : Fin k) :
    a.succ ∈ rowLift k S ↔ a ∈ S :=
  Finset.mem_map' (Fin.succEmb k)

private def liftedRows {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) : Fin (m+1) → ↥(coverLift k M) :=
  fun j => ⟨rowLift k (rows j).val, Finset.mem_map.mpr ⟨(rows j).val, (rows j).property, rfl⟩⟩

private theorem liftedRows_bij {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) :
    Function.Bijective (liftedRows rows) := by
  constructor
  · intro i j eq
    exact bij.injective (Subtype.ext ((rowLift k).injective (congrArg Subtype.val eq)))
  · intro S
    obtain ⟨A, hA, eq⟩ := Finset.mem_map.mp S.property
    obtain ⟨j, hj⟩ := bij.surjective ⟨A,hA⟩
    exact ⟨j, Subtype.ext ((congrArg (fun U : ↥M => rowLift k U.val) hj).trans eq)⟩

private theorem mask_zero {k : ℕ} (M : Finset (Finset (Fin k))) :
    mask (coverLift k M) 0 = ∅ := by
  ext S
  constructor
  · intro member
    obtain ⟨hS, h⟩ := mem_filter.mp member
    obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hS
    exact (lift_zero A h).elim
  · simp

private theorem mask_succ {k : ℕ} (M : Finset (Finset (Fin k))) (a : Fin k) :
    mask (coverLift k M) a.succ = coverLift k (mask M a) := by
  ext S
  simp only [mask, mem_filter]
  constructor
  · rintro ⟨hs,h⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_map.mpr ⟨A, mem_filter.mpr ⟨hA,(lift_succ A a).mp h⟩,rfl⟩
  · intro hs
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hs
    exact ⟨Finset.mem_map.mpr ⟨A,(mem_filter.mp hA).1,rfl⟩,
      (lift_succ A a).mpr (mem_filter.mp hA).2⟩

private theorem liftedGroups {k : ℕ} (M : Finset (Finset (Fin k))) :
    groups (coverLift k M) = insert ∅ ((groups M).map (coverLift k)) := by
  ext W
  simp only [groups, mem_image, mem_univ, true_and, mem_insert, mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · exact Or.inl (mask_zero M)
    · exact Or.inr ⟨mask M i, ⟨i,rfl⟩, (mask_succ M i).symm⟩
  · rintro (rfl | ⟨_, ⟨i,rfl⟩, rfl⟩)
    · exact ⟨0,mask_zero M⟩
    · exact ⟨i.succ, mask_succ M i⟩

private def groupLift {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) :
    ↥(groups (coverLift k M)) :=
  ⟨coverLift k g.val, by
    rw [liftedGroups]
    exact mem_insert_of_mem (mem_map.mpr ⟨g.val,g.property,rfl⟩)⟩

private theorem member_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (g : ↥(groups M)) (i : Fin (m+1)) :
    groupMember (liftedRows rows) i (groupLift M g) = groupMember rows i g := by
  unfold groupMember
  exact Bool.decide_congr (Finset.mem_map' (rowLift k))

private theorem regular_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2) :
    ∀ g, g ≠ groupLift M ex → (changes (groupMember (liftedRows rows)) g).card ≤ 2 := by
  intro g different
  have member : g.val ∈ insert ∅ ((groups M).map (coverLift k)) :=
    Eq.mp (congrArg (fun collection => g.val ∈ collection) (liftedGroups M)) g.property
  rcases mem_insert.mp member with empty | mapped
  · have constant (i : Fin (m+1)) : groupMember (liftedRows rows) i g = false := by
      simp [groupMember, empty]
    simp [changes, constant]
  · obtain ⟨W,hW,eq⟩ := mem_map.mp mapped
    let old : ↥(groups M) := ⟨W,hW⟩
    have geq : groupLift M old = g := Subtype.ext eq
    have differentOld : old ≠ ex := fun h => different (geq.symm.trans (congrArg (groupLift M) h))
    rw [← geq]
    simpa only [changes, member_lift] using regular old differentOld

private theorem threshold_lift {k : ℕ} {M : Finset (Finset (Fin k))}
    (threshold : NaturalThreshold M) : NaturalThreshold (coverLift k M) := by
  classical
  obtain ⟨weights,quota,represents⟩ := threshold
  let lifted : Fin (k+1) → ℕ := Fin.cases 0 weights
  refine ⟨lifted,quota, ?_⟩
  intro T
  let S : Finset (Fin k) := univ.filter fun a => a.succ ∈ T
  have row_sub (U : Finset (Fin k)) : rowLift k U ⊆ T ↔ U ⊆ S := by
    constructor
    · intro incl a ha
      exact mem_filter.mpr ⟨mem_univ a, incl ((lift_succ U a).mpr ha)⟩
    · intro incl a
      refine Fin.cases (fun h => (lift_zero U h).elim) (fun i hi => ?_) a
      exact (mem_filter.mp (incl ((lift_succ U i).mp hi))).2
  have subsetT : rowLift k S ⊆ T := (row_sub S).mpr Subset.rfl
  have extra (a : Fin (k+1)) (ha : a ∈ T) (missing : a ∉ rowLift k S) : lifted a = 0 := by
    revert ha missing
    refine Fin.cases (by simp [lifted]) (fun i hi miss => ?_) a
    exact (miss ((lift_succ S i).mpr (mem_filter.mpr ⟨mem_univ i,hi⟩))).elim
  have weightsEq : (∑ a ∈ T, lifted a) = ∑ a ∈ S, weights a := by
    rw [← sum_subset subsetT (fun a ha missing => extra a ha missing)]
    simp [rowLift, sum_map, lifted, Fin.succEmb]
  unfold winning
  rw [weightsEq]
  change (∃ U ∈ coverLift k M, U ⊆ T) ↔ winning weights quota S
  rw [← represents S]
  constructor
  · rintro ⟨U, inLift, incl⟩
    obtain ⟨A, hA, rfl⟩ := mem_map.mp inLift
    exact ⟨A, hA, (row_sub A).mp incl⟩
  · rintro ⟨A, hA, incl⟩
    exact ⟨rowLift k A, mem_map.mpr ⟨A, hA, rfl⟩, (row_sub A).mpr incl⟩

private theorem row_score {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k))
    (x : Fin (k+1) → R) :
    signedAxisScore (rowLift k S) x = signedAxisScore S (fun a => x a.succ) - x 0 := by
  unfold signedAxisScore
  rw [Fin.sum_univ_succ]
  simp [lift_zero, lift_succ]
  abel

private theorem real_translation {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ) (z : ℝ) :
    z ∈ realScores (coverLift k M) r (liftedRows rows) ↔
      z + (r % 2 : ℕ) ∈ realScores M r rows := by
  rw [real_score_iff_axis_labels _ _ _ (liftedRows_bij rows bij).surjective,
    real_score_iff_axis_labels _ _ _ bij.surjective]
  constructor
  · rintro ⟨x,box,score⟩
    refine ⟨fun a => x a.succ, fun a => box a.succ, fun S hS => ?_⟩
    have h := score (rowLift k S) (mem_map.mpr ⟨S,hS,rfl⟩)
    rw [row_score] at h
    linarith [(box 0).1]
  · rintro ⟨x,box,score⟩
    let lifted : Fin (k+1) → ℝ := Fin.cases (r % 2 : ℕ) x
    refine ⟨lifted, ?_, ?_⟩
    · have h : r % 2 ≤ r := by omega
      exact fun a => Fin.cases ⟨le_rfl, Nat.cast_le.mpr h⟩ box a
    · intro S hS
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
      rw [row_score]
      change z ≤ signedAxisScore A x - (r % 2 : ℕ)
      linarith [score A hA]

private theorem axesAt_lift_card {k : ℕ} (M W : Finset (Finset (Fin k))) :
    (axesAt (coverLift k M) (coverLift k W)).card =
      (axesAt M W).card + if W = ∅ then 1 else 0 := by
  classical
  let S := (axesAt M W).map (Fin.succEmb k)
  have not_zero : 0 ∉ S := by
    simp [S, Fin.succEmb, Fin.succ_ne_zero]
  have fiber : axesAt (coverLift k M) (coverLift k W) =
      if W = ∅ then insert 0 S else S := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have empty_iff : (∅ : Finset (Finset (Fin (k+1)))) = coverLift k W ↔ W = ∅ := by
        constructor
        · intro h
          apply (coverLift k).injective
          simpa [coverLift] using h.symm
        · rintro rfl
          simp [coverLift]
      simp only [axesAt, mem_filter, mem_univ, true_and, mask_zero, empty_iff]
      by_cases hW : W = ∅ <;> simp [hW, not_zero]
    · have same : j.succ ∈ S ↔ mask M j = W := by
        change (Fin.succEmb k) j ∈ S ↔ _
        simp only [S, mem_map', axesAt, mem_filter, mem_univ, true_and]
      by_cases hW : W = ∅ <;>
        simp [axesAt, mask_succ, (coverLift k).injective.eq_iff, hW, Fin.succ_ne_zero, same]
  rw [fiber]
  by_cases hW : W = ∅
  · rw [ite_eq_left hW, card_insert_of_notMem not_zero, ite_eq_left hW]
    simp [S]
  · simp [hW, S]

private theorem axesAt_empty_of_unoccupied {k : ℕ} (M : Finset (Finset (Fin k)))
    (missing : ∅ ∉ groups M) : axesAt M ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact missing (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)

private theorem lifted_grid_row {k : ℕ} (M : Finset (Finset (Fin k))) (A : Finset (Fin k))
    (x : Finset (Finset (Fin (k+1))) → ℤ) :
    (∑ W ∈ groups (coverLift k M), (if rowLift k A ∈ W then 1 else -1) * x W) =
      (∑ W ∈ (groups M).erase ∅, (if A ∈ W then 1 else -1) * x (coverLift k W)) - x ∅ := by
  classical
  have lift_empty : coverLift k (∅ : Finset (Finset (Fin k))) = ∅ := rfl
  have groups_eq :
      groups (coverLift k M) = insert ∅ (((groups M).erase ∅).map (coverLift k)) := by
    rw [liftedGroups]
    ext W
    simp only [mem_insert, mem_map, mem_erase]
    constructor
    · rintro (rfl | ⟨V, hV, rfl⟩)
      · exact Or.inl rfl
      · by_cases h : V = ∅
        · exact Or.inl (h ▸ lift_empty)
        · exact Or.inr ⟨V, ⟨h, hV⟩, rfl⟩
    · rintro (rfl | ⟨V, hV, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨V, hV.2, rfl⟩
  have empty_missing : ∅ ∉ ((groups M).erase ∅).map (coverLift k) := by
    rw [← lift_empty, mem_map']
    simp
  rw [groups_eq, sum_insert empty_missing, sum_map]
  simp only [notMem_empty, ite_false, neg_one_mul]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  apply sum_congr rfl
  intro W _
  change (if rowLift k A ∈ W.map (rowLift k) then 1 else -1) * _ = _
  simp only [mem_map']

private theorem grid_row_erase_empty {k : ℕ} (M : Finset (Finset (Fin k))) (A : Finset (Fin k))
    (x : Finset (Finset (Fin k)) → ℤ) :
    (∑ W ∈ groups M, (if A ∈ W then 1 else -1) * x W) =
      (∑ W ∈ (groups M).erase ∅, (if A ∈ W then 1 else -1) * x W) -
        (if ∅ ∈ groups M then x ∅ else 0) := by
  classical
  by_cases h : ∅ ∈ groups M
  · rw [← sum_erase_add _ _ h]
    simp [h, sub_eq_add_neg]
  · simp [h, erase_eq_of_notMem h]

private theorem grid_translation {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ) (z : ℤ) :
    achieves (groupedBest (coverLift k M) r (liftedRows rows)) z ↔
      achieves (groupedBest M r rows) (z + (r % 2 : ℕ)) := by
  classical
  rw [groupedBest_correct _ _ _ (liftedRows_bij rows bij).surjective,
    groupedBest_correct _ _ _ bij.surjective]
  let p : ℤ := r % 2
  let bottom := low M r ∅
  let top := high M r ∅
  have empty_mem : ∅ ∈ groups (coverLift k M) := by rw [liftedGroups]; exact mem_insert_self _ _
  have lift_empty : coverLift k (∅ : Finset (Finset (Fin k))) = ∅ := rfl
  have empty_bottom : low (coverLift k M) r ∅ = bottom + p := by
    rw [← lift_empty]
    change ((axesAt (coverLift k M) (coverLift k ∅)).card : ℤ) * p = bottom + p
    simp [axesAt_lift_card, Nat.cast_add, add_mul, bottom, low, p]
  have empty_top : high (coverLift k M) r ∅ = top + r := by
    rw [← lift_empty]
    change ((axesAt (coverLift k M) (coverLift k ∅)).card : ℤ) * r = top + r
    simp [axesAt_lift_card, Nat.cast_add, add_mul, top, high]
  have bottom_le_top : bottom ≤ top := by
    exact mul_le_mul_of_nonneg_left (by dsimp [p]; omega :
      ((r % 2 : ℕ) : ℤ) ≤ (r : ℤ)) (by positivity)
  have top_parity : (top - bottom) % 2 = 0 := by
    change (((axesAt M ∅).card : ℤ) * (r : ℤ) -
      (axesAt M ∅).card * (r % 2 : ℕ)) % 2 = 0
    rw [span (axesAt M ∅).card r, add_sub_cancel_left]
    omega
  have empty_of_absent (missing : ∅ ∉ groups M) : bottom = 0 ∧ top = 0 := by
    simp [bottom, top, low, high, axesAt_empty_of_unoccupied M missing]
  have same_low (W : Finset (Finset (Fin k))) (hW : W ≠ ∅) :
      low (coverLift k M) r (coverLift k W) = low M r W := by
    simp [low, axesAt_lift_card, hW]
  have same_high (W : Finset (Finset (Fin k))) (hW : W ≠ ∅) :
      high (coverLift k M) r (coverLift k W) = high M r W := by
    simp [high, axesAt_lift_card, hW]
  constructor
  · rintro ⟨x, box, score⟩
    have hEmpty := box ∅ empty_mem
    rw [empty_bottom, empty_top] at hEmpty
    -- The absent pattern enters each row negatively. Clipping keeps its old
    -- parity and can only increase the old score after removing the new axis.
    let y (W : Finset (Finset (Fin k))) :=
      if W = ∅ then min (x ∅ - p) top else x (coverLift k W)
    have yEmpty : y ∅ = min (x ∅ - p) top := by simp [y]
    have yBound : bottom ≤ y ∅ ∧ y ∅ ≤ top ∧ (y ∅ - bottom) % 2 = 0 := by
      rw [yEmpty]
      rcases min_choice (x ∅ - p) top with h | h
      · rw [h]
        omega
      · rw [h]
        exact ⟨bottom_le_top, le_rfl, top_parity⟩
    refine ⟨y, ?_, ?_⟩
    · intro W hW
      by_cases h : W = ∅
      · subst W
        exact yBound
      · have hLift : coverLift k W ∈ groups (coverLift k M) :=
          (groupLift M ⟨W, hW⟩).property
        simpa [y, h, same_low W h, same_high W h] using box (coverLift k W) hLift
    · intro S hS
      have h := score (rowLift k S) (mem_map.mpr ⟨S, hS, rfl⟩)
      rw [lifted_grid_row] at h
      rw [grid_row_erase_empty M S y]
      have absentReadout : (if ∅ ∈ groups M then y ∅ else 0) = y ∅ := by
        by_cases occupied : ∅ ∈ groups M
        · simp [occupied]
        · have eq := empty_of_absent occupied
          simp [occupied]
          omega
      rw [absentReadout]
      have sums :
          (∑ W ∈ (groups M).erase ∅, (if S ∈ W then 1 else -1) * y W) =
            ∑ W ∈ (groups M).erase ∅, (if S ∈ W then 1 else -1) * x (coverLift k W) := by
        apply sum_congr rfl
        intro W hW
        simp [y, (mem_erase.mp hW).1]
      rw [sums]
      have hy := (min_le_left (x ∅ - p) top)
      rw [← yEmpty] at hy
      change z + p ≤ _
      omega
  · rintro ⟨x, box, score⟩
    let oldEmpty := if ∅ ∈ groups M then x ∅ else 0
    let y (W : Finset (Finset (Fin (k+1)))) :=
      if W = ∅ then oldEmpty + p else x (Function.invFun (coverLift k) W)
    have yEmpty : y ∅ = oldEmpty + p := by simp [y]
    have yLift (W : Finset (Finset (Fin k))) (hW : W ≠ ∅) :
        y (coverLift k W) = x W := by
      have h : coverLift k W ≠ ∅ := fun eq =>
        hW ((coverLift k).injective (eq.trans lift_empty.symm))
      simp [y, h, Function.leftInverse_invFun (coverLift k).injective W]
    have yBoxEmpty :
        low (coverLift k M) r ∅ ≤ y ∅ ∧ y ∅ ≤ high (coverLift k M) r ∅ ∧
          (y ∅ - low (coverLift k M) r ∅) % 2 = 0 := by
      have small_step : p ≤ (r : ℤ) := by dsimp [p]; omega
      rw [empty_bottom, empty_top, yEmpty]
      by_cases h : ∅ ∈ groups M
      · have hx := box ∅ h
        change bottom ≤ x ∅ ∧ x ∅ ≤ top ∧ (x ∅ - bottom) % 2 = 0 at hx
        simp only [oldEmpty, ite_eq_left h]
        omega
      · obtain ⟨hb, ht⟩ := empty_of_absent h
        simp [oldEmpty, h, hb, ht, small_step]
    refine ⟨y, ?_, ?_⟩
    · intro W hW
      rw [liftedGroups] at hW
      rcases mem_insert.mp hW with rfl | mapped
      · exact yBoxEmpty
      · obtain ⟨A, hA, rfl⟩ := mem_map.mp mapped
        by_cases h : A = ∅
        · simpa only [h, lift_empty] using yBoxEmpty
        · rw [same_low A h, same_high A h, yLift A h]
          exact box A hA
    · intro S hS
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
      have h := score A hA
      rw [grid_row_erase_empty] at h
      rw [lifted_grid_row, yEmpty]
      have sums :
          (∑ W ∈ (groups M).erase ∅, (if A ∈ W then 1 else -1) * y (coverLift k W)) =
            ∑ W ∈ (groups M).erase ∅, (if A ∈ W then 1 else -1) * x W := by
        apply sum_congr rfl
        intro W hW
        rw [yLift W (mem_erase.mp hW).1]
      rw [sums]
      change z + p ≤ _ - oldEmpty at h
      omega

private theorem floor_gap_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ)
    (ex : ↥(groups M)) (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (vary : ∃ j, groupMember rows j ex ≠ groupMember rows 0 ex) :
    floorGap (coverLift k M) (liftedRows rows) r = floorGap M rows r := by
  have real_attained : ∃ R, IsGreatest (realScores M r rows) R := by
    obtain ⟨_,_,_,_,_,_,h⟩ := grouped_real_optimum_one_exception (r := r) M rows ex regular vary
    exact ⟨_, h⟩
  have grid_attained : ∃ G, groupedBest M r rows = some G := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ :=
      grouped_integer_optimum_one_exception (r := r) M rows bij.surjective ex regular vary
    exact ⟨_, h⟩
  obtain ⟨R, hr⟩ := real_attained
  obtain ⟨G, hg⟩ := grid_attained
  have hr' : IsGreatest (realScores (coverLift k M) r (liftedRows rows)) (R - (r % 2 : ℕ)) := by
    constructor
    · apply (real_translation rows bij r _).mpr
      simpa using hr.1
    · intro z hz
      have h := hr.2 ((real_translation rows bij r z).mp hz)
      linarith
  have hg' : groupedBest (coverLift k M) r (liftedRows rows) = some (G - (r % 2 : ℕ)) := by
    have atShift : achieves (groupedBest (coverLift k M) r (liftedRows rows)) (G - (r % 2 : ℕ)) := by
      apply (grid_translation rows bij r _).mpr
      exact ⟨G,hg,by omega⟩
    obtain ⟨value, read, lower⟩ := atShift
    obtain ⟨other, other_read, upper⟩ :=
      (grid_translation rows bij r value).mp ⟨value,read,le_rfl⟩
    have other_eq : G = other := Option.some.inj (hg.symm.trans other_read)
    have eq : value = G - (r % 2 : ℕ) := by omega
    rwa [eq] at read
  simp only [floorGap, hr.csSup_eq, hr'.csSup_eq, hg, hg', Option.getD_some]
  rw [Int.cast_sub, Int.cast_natCast]
  ring_nf

/-- Any uniform odd-radius cutoff for one more bilateral axis is valid for the original axis count. -/
theorem physical_cutoff_of_succ (k cut : ℕ) :
    PhysicalCutoff (k+1) cut → PhysicalCutoff k cut := by
  intro cutoff
  apply (uniform_physical_cutoff_iff_finite_window k cut).mpr
  intro M m rows ex threshold length room bij regular vary r low high odd
  have sizeEq : (coverLift k M).card = M.card := card_map _
  have liftedVary : ∃ j, groupMember (liftedRows rows) j (groupLift M ex) ≠
      groupMember (liftedRows rows) 0 (groupLift M ex) := by
    simpa only [member_lift] using vary
  have comparison := (uniform_physical_cutoff_iff_finite_window (k+1) cut).mp cutoff
    (coverLift k M) m (liftedRows rows) (groupLift M ex) (threshold_lift threshold)
    (length.trans sizeEq.symm) (by rw [sizeEq]; omega) (liftedRows_bij rows bij)
    (regular_lift rows ex regular) liftedVary r low (by omega) odd
  rw [floor_gap_lift rows bij _ ex regular vary, floor_gap_lift rows bij _ ex regular vary] at comparison
  exact comparison

end D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
