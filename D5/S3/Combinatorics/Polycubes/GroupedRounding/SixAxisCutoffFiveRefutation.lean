/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation.refutes_cutoff_through_five; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation.claim
   digest: A six-axis cover with one exceptional pattern has different floor gaps at radii five and nine. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores

/-! The five-row natural-threshold cover below changes its floor gap between
odd radii five and nine, excluding these early uniform cutoffs on six axes. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill ParityScoreRounding
open FiniteOddRadiusOnset FourAxisOddRadiusOnset RealAxisScores OddRadiusOneExceptionEventual

private def listed : Fin 5 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {1, 2, 3}, {0, 3}, {0, 4, 5}]

private def weights : Fin 6 → ℕ := ![7, 3, 3, 3, 1, 1]

private def cover : Finset (Finset (Fin 6)) := univ.image listed

private def order (i : Fin (4 + 1)) : ↥cover := ⟨listed i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Bijective order := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem threshold : NaturalThreshold cover := by
  refine ⟨weights, 9, ?_⟩
  unfold winning
  decide +kernel

private def asGroup (i : Fin 5) : ↥(groups cover) :=
  ⟨mask cover i.castSucc, mem_image_of_mem _ (mem_univ _)⟩

private noncomputable def groupIndex : Fin 5 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel)

private def sizes : Fin 5 → ℤ := ![1, 1, 1, 1, 2]

private theorem low_five : ∀ i, low cover 5 (asGroup i).val = sizes i := by
  decide +kernel

private theorem high_five : high cover 5 (asGroup 0).val = 5 := by
  decide +kernel

private def rowScore {R : Type*} [Ring R] (x : Fin 5 → R) : Fin 5 → R :=
  ![x 0 + x 1 - x 2 - x 3 - x 4, x 0 - x 1 + x 2 - x 3 - x 4,
    -x 0 + x 1 + x 2 + x 3 - x 4, x 0 - x 1 - x 2 + x 3 - x 4,
    x 0 - x 1 - x 2 - x 3 + x 4]

private def rowBits : Fin 5 → Fin 5 → Bool :=
  ![![true, true, false, false, false], ![true, false, true, false, false],
    ![false, true, true, true, false], ![true, false, false, true, false],
    ![true, false, false, false, true]]

private theorem member_eq : ∀ j i, decide ((order j).val ∈ (asGroup i).val) = rowBits j i := by
  decide +kernel

private theorem score_real_upper (r : ℕ) (s : ℝ)
    (feasible : s ∈ realScores cover r order) :
    s ≤ 0 := by
  obtain ⟨x, _, scores⟩ :=
    (real_score_iff_axis_labels cover r order complete.surjective s).mp feasible
  have first := scores (order 2).val (order 2).property
  have second := scores (order 4).val (order 4).property
  have cancel : signedAxisScore (order 2).val x + signedAxisScore (order 4).val x = 0 := by
    unfold signedAxisScore
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    fin_cases i <;> norm_num [order, listed]
  linarith

private theorem real_five_zero : IsGreatest (realScores cover 5 order) (0 : ℝ) := by
  refine ⟨(real_score_iff_axis_labels cover 5 order complete.surjective 0).mpr ?_,
    fun _ h => score_real_upper 5 _ h⟩
  let x : Fin 6 → ℝ := ![5, 2, 2, 3, 1, 1]
  refine ⟨x, fun i => ?_, fun S member => ?_⟩
  · fin_cases i <;> norm_num [x]
  · obtain ⟨j, hj⟩ := complete.surjective ⟨S, member⟩
    have hjval : (order j).val = S := congrArg Subtype.val hj
    rw [← hjval]
    fin_cases j <;> norm_num [signedAxisScore, order, listed, x, Fin.sum_univ_succ]

private theorem grid_lower (r : ℕ) (x : Fin 6 → ℤ)
    (legal : ∀ i, parityOK (r % 2 : ℕ) r (x i))
    (bound : ∀ i, (-(2 : ℤ)) ≤ signedAxisScore (listed i) x) :
    achieves (groupedBest cover r order) (-2) := by
  apply grouped_grid_score_of_axis_labels cover r order complete.surjective (-2) x legal
  intro S hS
  obtain ⟨j, hj⟩ := complete.surjective ⟨S, hS⟩
  have hjval : (order j).val = S := congrArg Subtype.val hj
  rw [← hjval]
  exact bound j

private theorem grid_five_no_minus_one : ¬ achieves (groupedBest cover 5 order) (-1) := by
  intro possible
  obtain ⟨y, box, rowBounds⟩ :=
    (groupedBest_correct cover 5 order complete.surjective (-1)).mp possible
  let x (i : Fin 5) : ℤ := y (asGroup i).val
  have read (j : Fin 5) :
      (∑ i : Fin 5, (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) * x i) =
        rowScore x j := by
    have cond_eq (i : Fin 5) :
        (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) =
          (if rowBits j i then 1 else -1) := by
      by_cases h : (order j).val ∈ (asGroup i).val
      · have bit : rowBits j i = true := (member_eq j i).symm.trans (decide_eq_true h)
        simp [h, bit]
      · have bit : rowBits j i = false := (member_eq j i).symm.trans (decide_eq_false h)
        simp [h, bit]
    simp_rw [cond_eq]
    fin_cases j <;> simp [rowBits, rowScore, Fin.sum_univ_succ] <;> ring
  have scores (j : Fin 5) : -1 ≤ rowScore x j := by
    have h := rowBounds (order j).val (order j).property
    rw [← Finset.sum_coe_sort, ← groupIndex.sum_comp] at h
    change -1 ≤ ∑ i : Fin 5, (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) * x i at h
    rwa [read] at h
  have parity (i : Fin 5) : (x i - sizes i) % 2 = 0 := by
    simpa only [low_five] using (box (asGroup i).val (asGroup i).property).2.2
  have h0 := parity 0
  have h1 := parity 1
  have h2 := parity 2
  have h3 := parity 3
  have h4 := parity 4
  norm_num [sizes] at h0 h1 h2 h3 h4
  have nonnegative (j : Fin 5) : 0 ≤ rowScore x j := by
    have h := scores j
    fin_cases j <;> norm_num [rowScore] at h ⊢ <;> omega
  have first := nonnegative 0
  have second := nonnegative 1
  have third := nonnegative 2
  have fourth := nonnegative 3
  have fifth := nonnegative 4
  have top : x 0 ≤ 5 := by
    simpa only [high_five] using (box (asGroup 0).val (asGroup 0).property).2.1
  have bottom : 2 ≤ x 4 := by
    simpa only [low_five, show sizes 4 = 2 by rfl] using
      (box (asGroup 4).val (asGroup 4).property).1
  norm_num [rowScore] at first second third fourth fifth
  omega

private theorem gap_five : floorGap cover order 5 = 1 := by
  let witness : Fin 6 → ℤ := ![3, 1, 1, 1, 1, 1]
  have attainable := grid_lower 5 witness
    (fun i => by fin_cases i <;> norm_num [witness, parityOK])
    (fun i => by fin_cases i <;> norm_num [witness, listed, signedAxisScore, Fin.sum_univ_succ])
  obtain ⟨p, exactBest, floorBound⟩ := attainable
  have noHigher : ¬ (-1 ≤ p) := fun h => grid_five_no_minus_one ⟨p, exactBest, h⟩
  have hp : p = -2 := by omega
  rw [floorGap, exactBest, hp, real_five_zero.csSup_eq]
  norm_num

private theorem gap_nine : floorGap cover order 9 = 0 := by
  let witness : Fin 6 → ℤ := ![7, 3, 3, 3, 1, 1]
  have attainable : achieves (groupedBest cover 9 order) 0 := by
    apply grouped_grid_score_of_axis_labels cover 9 order complete.surjective 0 witness
    · intro i
      fin_cases i <;> norm_num [witness, parityOK]
    · intro S hS
      obtain ⟨j, hj⟩ := complete.surjective ⟨S, hS⟩
      have hjval : (order j).val = S := congrArg Subtype.val hj
      rw [← hjval]
      fin_cases j <;> norm_num [witness, order, listed, signedAxisScore, Fin.sum_univ_succ]
  obtain ⟨p, exactBest, ge⟩ := attainable
  have feasible := grid_threshold_real cover order 9 complete.surjective p ⟨p, exactBest, le_rfl⟩
  have upper := score_real_upper 9 _ feasible
  have hp : p = 0 := by
    exact_mod_cast le_antisymm upper (show (0 : ℝ) ≤ (p : ℝ) by exact_mod_cast ge)
  have realZero : IsGreatest (realScores cover 9 order) (0 : ℝ) := by
    refine ⟨?_, fun _ hs => score_real_upper 9 _ hs⟩
    simpa only [hp, Int.cast_zero] using feasible
  rw [floorGap, exactBest, hp, realZero.csSup_eq]
  norm_num

/-- Some natural cutoff at most five gives the required physical period on six axes. -/
def claim : Prop := ∃ cut : ℕ, cut ≤ 5 ∧ PhysicalCutoff 6 cut

/-- The five-to-nine comparison refutes every six-axis cutoff at most five. -/
theorem refutes_cutoff_through_five : ¬ claim := by
  rintro ⟨cut, early, cutoff⟩
  have regular : ∀ g, g ≠ asGroup 1 → (changes (groupMember order) g).card ≤ 2 := by
    decide +kernel
  have varies : ∃ i, groupMember order i (asGroup 1) ≠ groupMember order 0 (asGroup 1) :=
    ⟨1, by decide +kernel⟩
  have compare := (uniform_physical_cutoff_iff_finite_window 6 cut).mp cutoff
    cover 4 order (asGroup 1) threshold (by decide +kernel) (by decide +kernel)
    complete regular varies 5 early (by decide) (by decide)
  rw [gap_nine, gap_five] at compare
  exact (by decide : (0 : ℤ) ≠ 1) compare

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
