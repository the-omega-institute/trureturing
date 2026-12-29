/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.refutes_cutoff_through_five; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.claim
   digest: A required seventh axis preserves the radius-five failure of the six-axis cutoff. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

/-! A required extra axis carries a radius-five cutoff failure to seven axes. -/

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill ParityScoreRounding
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.FourAxisOddRadiusOnset
open GroupedRounding.RealAxisScores GroupedRounding.OddRadiusOneExceptionEventual

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation

private def listed : Fin 5 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3, 4}, {0, 1, 4}, {0, 1, 5, 6}]

private def weights : Fin 7 → ℕ := ![10, 7, 3, 3, 3, 1, 1]

private def cover : Finset (Finset (Fin 7)) := univ.image listed

private def order (i : Fin (4 + 1)) : ↥cover := ⟨listed i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Bijective order := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem threshold : NaturalThreshold cover := by
  refine ⟨weights, 19, ?_⟩
  unfold winning
  decide +kernel

private def exception : ↥(groups cover) :=
  ⟨mask cover 2, mem_image_of_mem _ (mem_univ _)⟩

private theorem groups_regular : ∀ g, g ≠ exception → (changes (groupMember order) g).card ≤ 2 := by
  decide +kernel

private theorem exception_varies :
    ∃ i, groupMember order i exception ≠ groupMember order 0 exception := by
  decide +kernel

private theorem real_upper (r : ℕ) (s : ℝ) (feasible : s ∈ realScores cover r order) :
    s ≤ r := by
  obtain ⟨x, bounds, scores⟩ :=
    (real_score_iff_axis_labels cover r order complete.surjective s).mp feasible
  have score₂ := scores (listed 2) (mem_image_of_mem _ (mem_univ _))
  have score₄ := scores (listed 4) (mem_image_of_mem _ (mem_univ _))
  norm_num [listed, signedAxisScore, Fin.sum_univ_succ] at score₂ score₄
  linarith [(bounds 0).2]

private theorem real_five : IsGreatest (realScores cover 5 order) (5 : ℝ) := by
  refine ⟨(real_score_iff_axis_labels cover 5 order complete.surjective 5).mpr ?_,
    fun s hs => real_upper 5 s hs⟩
  let x : Fin 7 → ℝ := ![5, 5, 2, 2, 3, 1, 1]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x]
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    fin_cases j <;> norm_num [x, listed, signedAxisScore, Fin.sum_univ_succ]


private def asGroup (i : Fin 6) : ↥(groups cover) :=
  ⟨mask cover i.castSucc, mem_image_of_mem _ (mem_univ _)⟩

private noncomputable def groupIndex : Fin 6 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel)

private def signs : Fin 5 → Fin 6 → ℤ :=
  ![![1, 1, 1, -1, -1, -1], ![1, 1, -1, 1, -1, -1], ![1, -1, 1, 1, 1, -1],
    ![1, 1, -1, -1, 1, -1], ![1, 1, -1, -1, -1, 1]]

private theorem signed_groups : ∀ (j : Fin 5) (i : Fin 6),
    (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) = signs j i := by decide +kernel

private def sizes : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 2]

private theorem lower_five : ∀ i, low cover 5 (asGroup i).val = sizes i := by decide +kernel

private theorem upper_five : ∀ i : Fin 5, high cover 5 (asGroup i.castSucc).val = 5 := by
  decide +kernel

private theorem grid_five_no_four : ¬ achieves (groupedBest cover 5 order) 4 := by
  intro h
  obtain ⟨y, box, scores⟩ := (groupedBest_correct cover 5 order complete.surjective 4).mp h
  let x (i : Fin 6) : ℤ := y (asGroup i).val
  have b (i : Fin 6) := box (asGroup i).val (asGroup i).property
  have parity (i : Fin 6) : (x i - sizes i) % 2 = 0 := by
    simpa only [x, lower_five] using (b i).2.2
  have s (j : Fin 5) : 4 ≤ ∑ i : Fin 6, signs j i * x i := by
    have row := scores (order j).val (order j).property
    rw [← Finset.sum_coe_sort, ← groupIndex.sum_comp] at row
    change 4 ≤ ∑ i : Fin 6, (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) * x i at row
    simpa only [signed_groups] using row
  have p₀ := parity 0
  have p₁ := parity 1
  have p₂ := parity 2
  have p₃ := parity 3
  have p₄ := parity 4
  have p₅ := parity 5
  have s₀ := s 0
  have s₁ := s 1
  have s₂ := s 2
  have s₃ := s 3
  have s₄ := s 4
  have cap : x 1 ≤ 5 := by
    simpa only [x, show (1 : Fin 6) = (1 : Fin 5).castSucc by decide, upper_five] using (b 1).2.1
  have required : x 0 ≤ 5 := by
    simpa only [x, show (0 : Fin 6) = (0 : Fin 5).castSucc by decide, upper_five] using (b 0).2.1
  have pair : 2 ≤ x 5 := by
    simpa only [x, lower_five, show sizes 5 = 2 by rfl] using (b 5).1
  norm_num [sizes] at p₀ p₁ p₂ p₃ p₄ p₅
  norm_num [signs, Fin.sum_univ_succ] at s₀ s₁ s₂ s₃ s₄
  omega

private theorem grid_at_five : groupedBest cover 5 order = some 3 := by
  let x : Fin 7 → ℤ := ![5, 3, 1, 1, 1, 1, 1]
  have lower : achieves (groupedBest cover 5 order) 3 := by
    apply grouped_grid_score_of_axis_labels cover 5 order complete.surjective 3 x
    · intro i
      fin_cases i <;> norm_num [x, parityOK]
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      fin_cases j <;> norm_num [x, listed, signedAxisScore, Fin.sum_univ_succ]
  obtain ⟨v, eq, le⟩ := lower
  have upper : ¬ 4 ≤ v := fun hv => grid_five_no_four ⟨v, eq, hv⟩
  rw [eq, show v = 3 by omega]

private theorem grid_at_nine : groupedBest cover 9 order = some 9 := by
  let x : Fin 7 → ℤ := ![9, 7, 3, 3, 3, 1, 1]
  have lower : achieves (groupedBest cover 9 order) 9 := by
    apply grouped_grid_score_of_axis_labels cover 9 order complete.surjective 9 x
    · intro i
      fin_cases i <;> norm_num [x, parityOK]
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      fin_cases j <;> norm_num [x, listed, signedAxisScore, Fin.sum_univ_succ]
  obtain ⟨v, eq, le⟩ := lower
  have real := grid_threshold_real cover order 9 complete.surjective v ⟨v, eq, le_rfl⟩
  have upper := real_upper 9 v real
  rw [eq, show v = 9 by exact_mod_cast le_antisymm upper (show (9 : ℝ) ≤ v by exact_mod_cast le)]
private theorem real_nine : IsGreatest (realScores cover 9 order) (9 : ℝ) := by
  refine ⟨(real_score_iff_axis_labels cover 9 order complete.surjective 9).mpr ?_,
    fun s hs => real_upper 9 s hs⟩
  let x : Fin 7 → ℝ := ![9, 7, 3, 3, 3, 1, 1]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x]
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    fin_cases j <;> norm_num [x, listed, signedAxisScore, Fin.sum_univ_succ]

/-- Some natural cutoff at most five suffices on seven bilateral axes. -/
def claim : Prop := ∃ cut : ℕ, cut ≤ 5 ∧ PhysicalCutoff 7 cut

/-- The five-to-nine comparison rules out every seven-axis cutoff at most five. -/
theorem refutes_cutoff_through_five : ¬ claim := by
  rintro ⟨cut, early, cutoff⟩
  have compare := (uniform_physical_cutoff_iff_finite_window 7 cut).mp cutoff
    cover 4 order exception threshold (by decide +kernel) (by decide +kernel)
    complete groups_regular exception_varies 5 early (by decide) (by decide)
  rw [floorGap, floorGap, grid_at_nine, grid_at_five, real_nine.csSup_eq, real_five.csSup_eq] at compare
  norm_num at compare


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation
