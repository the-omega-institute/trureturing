/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRefutation.claim; result=D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation.refutes_two_exception_floor; claim=D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation.claim
   digest: Eight cover rows with two exceptional groups refute the universal even-radius floor. -/

import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill

private def rows : Fin 8 → Finset (Fin 8) :=
  ![{0,1,4,5}, {0,1,4,6}, {0,3,4,6}, {0,3,5,6,7},
    {1,2,3,5,6,7}, {1,2,3,4,7}, {0,2,4,7}, {0,2,4,5}]

private def cover : Finset (Finset (Fin 8)) := univ.image rows

private def order (i : Fin 8) : ↥cover := ⟨rows i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Surjective order := by
  intro a
  obtain ⟨i, _, eqn⟩ := mem_image.mp a.property
  exact ⟨i, Subtype.ext eqn⟩

private def axisBit (i a : Fin 8) : Bool := decide (a ∈ rows i)

private theorem injective_mask : Function.Injective (mask cover) := by
  decide +kernel

private def integerScore (S : Finset (Fin 8)) (x : Fin 8 → Fin 2) : ℤ :=
  ∑ i, (if i ∈ S then (1 : ℤ) else -1) * (2 * (x i).val)

private theorem grid_upper :
    ∀ x : Fin 8 → Fin 2, ∃ S ∈ cover, integerScore S x ≤ 0 := by
  decide +kernel

private def realScore (S : Finset (Fin 8)) (x : Fin 8 → ℝ) : ℝ :=
  ∑ i, (if i ∈ S then (1 : ℝ) else -1) * x i

private def extremal : Fin 8 → ℤ := ![2,1,1,1,2,1,1,1]

private theorem extremal_score :
    ∀ i : Fin 8, ∑ j : Fin 8, (if j ∈ rows i then (1 : ℤ) else -1) * extremal j = 2 := by
  decide +kernel

private theorem paired_star_real_optimum :
    (∃ x : Fin 8 → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ 2) ∧ ∀ S ∈ cover, realScore S x = 2) ∧
    (∀ (x : Fin 8 → ℝ) (s : ℝ), (∀ a, 0 ≤ x a ∧ x a ≤ 2) →
      (∀ S ∈ cover, s ≤ realScore S x) → s ≤ 2) := by
  refine ⟨⟨fun i => (extremal i : ℝ), ?_, ?_⟩, ?_⟩
  · intro a
    change (0 : ℝ) ≤ (extremal a : ℝ) ∧ (extremal a : ℝ) ≤ 2
    exact_mod_cast (show (0 : ℤ) ≤ extremal a ∧ extremal a ≤ 2 from
      (by decide +kernel : ∀ a, 0 ≤ extremal a ∧ extremal a ≤ 2) a)
  · intro S h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    rw [← hi]
    have h := extremal_score i
    unfold realScore
    have cast : ((∑ j : Fin 8, (if j ∈ rows i then (1 : ℤ) else -1) *
      extremal j : ℤ) : ℝ) = 2 := by exact_mod_cast h
    push_cast at cast
    exact cast
  · intro x s hx hs
    have sum_lower : 8 * s ≤ ∑ i : Fin 8, realScore (rows i) x := by
      simpa using (Finset.sum_le_sum (s := univ) (fun i _ => hs (rows i)
        (mem_image_of_mem _ (mem_univ i))))
    have total : (∑ i : Fin 8, realScore (rows i) x) = 4 * (x 0 + x 4) := by
      norm_num [Fin.sum_univ_succ, realScore, rows]
      ring
    rw [total] at sum_lower
    linarith [(hx 0).2, (hx 4).2]

private def asGroup (i : Fin 8) : ↥(groups cover) :=
  ⟨mask cover i, mem_image_of_mem _ (mem_univ i)⟩

private noncomputable def axisGroups : Fin 8 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup
    ⟨fun _ _ h => injective_mask (congrArg Subtype.val h),
      fun g => by
        obtain ⟨i, _, hi⟩ := mem_image.mp g.property
        exact ⟨i, Subtype.ext hi⟩⟩

private theorem axesAt_eq (i : Fin 8) : axesAt cover (asGroup i).val = {i} := by
  ext a
  simp [axesAt, asGroup, injective_mask.eq_iff]

private theorem low_zero (g : ↥(groups cover)) : low cover 2 g.val = 0 := by
  simp [low]

private theorem cap_eq (i : Fin 8) : groupCapacity 2 (asGroup i) = 1 := by
  simp [groupCapacity, axesAt_eq]

private theorem high_eq (i : Fin 8) : high cover 2 (asGroup i).val = 2 := by
  simp [high, axesAt_eq]

private theorem bit_eq (j i : Fin 8) :
    groupMember order j (asGroup i) = axisBit j i := by
  have mem : rows j ∈ cover := (order j).property
  simp [groupMember, axisBit, asGroup, mask, order, mem]

private theorem score_eq (x : ↥(groups cover) → ℝ) (j : Fin 8) :
    originalRows (groupMember order) (rowOffset cover 2 (fun i => (order i).val)) x j =
      realScore (rows j) (fun i => 2 * x (asGroup i)) := by
  unfold originalRows realScore
  have offset : rowOffset cover 2 (fun i => (order i).val) j = 0 := by simp [rowOffset, low]
  rw [offset, Int.cast_zero, zero_add, ← axisGroups.sum_comp]
  change 2 * (∑ i : Fin 8, (coeff (groupMember order j (asGroup i)) : ℝ) *
    x (asGroup i)) = _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [bit_eq]
  by_cases h : i ∈ rows j <;> simp [axisBit, coeff, h]

private theorem paired_star_real_score_of_groups : IsGreatest (realScores cover 2 order) (2 : ℝ) := by
  obtain ⟨⟨x, hx, hs⟩, upper⟩ := paired_star_real_optimum
  have equiv (i : Fin 8) : axisGroups i = asGroup i := rfl
  constructor
  · let y (g : ↥(groups cover)) := x (axisGroups.symm g) / 2
    refine ⟨y, ?_, fun j => ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := axisGroups.surjective g
      have cap : groupCapacity 2 (axisGroups i) = 1 := cap_eq i
      rw [cap, Int.cast_one]
      dsimp [y]
      rw [Equiv.symm_apply_apply]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · rw [score_eq]
      have eq : (fun i => 2 * y (asGroup i)) = x := by
        funext i
        rw [← equiv]
        simp [y]
        ring
      rw [eq, hs (rows j) (order j).property]
  · rintro s ⟨y, hy, hr⟩
    apply upper (fun i => 2 * y (asGroup i)) s
    · intro i
      have h := hy (asGroup i)
      rw [cap_eq, Int.cast_one] at h
      constructor <;> linarith [h.1,h.2]
    · intro S hS
      obtain ⟨j, hj⟩ := complete ⟨S, hS⟩
      have eq : rows j = S := congrArg Subtype.val hj
      rw [← eq, ← score_eq]
      exact hr j

private theorem paired_star_grouped_best : groupedBest cover 2 order = some 0 := by
  have zero : achieves (groupedBest cover 2 order) 0 := by
    apply (groupedBest_correct cover 2 order complete 0).mpr
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro W hw
      obtain ⟨i, hi⟩ := axisGroups.surjective ⟨W,hw⟩
      have h : (asGroup i).val = W := congrArg Subtype.val hi
      rw [← h, low_zero, high_eq]
      norm_num
    · simp
  obtain ⟨p, hp, hn⟩ := zero
  obtain ⟨z, hz, hs⟩ := (groupedBest_correct cover 2 order complete p).mp ⟨p,hp,le_rfl⟩
  let x (i : Fin 8) : Fin 2 :=
    ⟨(z (asGroup i).val / 2).toNat, by
      have h := hz (asGroup i).val (asGroup i).property
      rw [low_zero, high_eq] at h
      omega⟩
  have xeq (i : Fin 8) : (2 * (x i).val : ℤ) = z (asGroup i).val := by
    have h := hz (asGroup i).val (asGroup i).property
    rw [low_zero, high_eq] at h
    dsimp [x]
    omega
  obtain ⟨S,hS,hx⟩ := grid_upper x
  have bound := hs S hS
  rw [← sum_coe_sort] at bound
  rw [← axisGroups.sum_comp] at bound
  change p ≤ ∑ i : Fin 8, (if S ∈ mask cover i then 1 else -1) * z (asGroup i).val at bound
  have eq : (∑ i : Fin 8, (if S ∈ mask cover i then 1 else -1) *
      z (asGroup i).val) = integerScore S x := by
    unfold integerScore
    apply sum_congr rfl
    intro i _
    rw [xeq]
    simp [mask,hS]
  rw [eq] at bound
  have pzero := le_antisymm (bound.trans hx) hn
  simpa [pzero] using hp

private theorem paired_star_tick_gap :
    rectangleTick 8 2 cover order = some 16 ∧
      ∃ s : ℝ, IsGreatest (realScores cover 2 order) s ∧
        (⌊(2 * ((2 : ℝ) + 1) * 8 - (8 : ℝ) * 2 + s) / 2⌋.toNat) = 17 := by
  refine ⟨?_, 2, paired_star_real_score_of_groups, ?_⟩
  · rw [rectangleTick, paired_star_grouped_best]
    rfl
  · norm_num

private theorem grouped_change_count (i : Fin 8) :
    (changes (groupMember order) (asGroup i)).card = (changes axisBit i).card := by
  have equal : changes (groupMember order) (asGroup i) = changes axisBit i := by
    unfold changes
    congr 1
    funext index
    simp only [bit_eq]
  rw [equal]

def claim : Prop :=
  ∀ {k m r : ℕ} (D : ℕ) (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M),
    Function.Surjective rows → r % 2 = 0 →
    (∀ g h j, 2 < (changes (groupMember rows) g).card →
      2 < (changes (groupMember rows) h).card →
      2 < (changes (groupMember rows) j).card →
      g = h ∨ g = j ∨ h = j) →
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat)

theorem refutes_two_exception_floor : ¬ claim := by
  intro law
  have pairs : ∀ i j l : Fin 8, 2 < (changes axisBit i).card →
      2 < (changes axisBit j).card → 2 < (changes axisBit l).card →
      i = j ∨ i = l ∨ j = l := by decide +kernel
  have bounds (g h j : ↥(groups cover))
      (hg : 2 < (changes (groupMember order) g).card)
      (hh : 2 < (changes (groupMember order) h).card)
      (hj : 2 < (changes (groupMember order) j).card) : g = h ∨ g = j ∨ h = j := by
    obtain ⟨a, rfl⟩ := axisGroups.surjective g
    obtain ⟨b, rfl⟩ := axisGroups.surjective h
    obtain ⟨c, rfl⟩ := axisGroups.surjective j
    change 2 < (changes (groupMember order) (asGroup a)).card at hg
    change 2 < (changes (groupMember order) (asGroup b)).card at hh
    change 2 < (changes (groupMember order) (asGroup c)).card at hj
    rw [grouped_change_count] at hg hh hj
    rcases pairs a b c hg hh hj with e | e | e
    · exact Or.inl (congrArg axisGroups e)
    · exact Or.inr (Or.inl (congrArg axisGroups e))
    · exact Or.inr (Or.inr (congrArg axisGroups e))
  obtain ⟨s, hbest, tick⟩ := law (r := 2) 8 cover order complete (by decide) bounds
  obtain ⟨expected, expectedBest, floor⟩ := paired_star_tick_gap.2
  have eq : s = expected := le_antisymm (expectedBest.2 hbest.1) (hbest.2 expectedBest.1)
  norm_num at floor tick
  rw [eq, floor, paired_star_tick_gap.1] at tick
  exact (by decide : (16 : ℕ) ≠ 17) (Option.some.inj tick)


end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation
