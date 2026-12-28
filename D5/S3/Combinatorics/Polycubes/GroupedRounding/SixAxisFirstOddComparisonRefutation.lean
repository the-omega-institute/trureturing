/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.refutes_first_odd_cutoff; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.claim
   digest: A six-axis cover with one exceptional pattern has different floor gaps at radii one and five. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisFirstOddComparisonRefutation

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill ParityScoreRounding
open FiniteOddRadiusOnset SmallOddRadiusOnset FourAxisOddRadiusOnset

open private floorGap_at_radius_one from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison

private def listed : Fin 4 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {1, 2, 3, 4, 5}, {0, 3, 4}]

private def weights : Fin 6 → ℕ := ![9, 4, 4, 2, 2, 1]

private def cover : Finset (Finset (Fin 6)) := univ.image listed

private def order (i : Fin (3 + 1)) : ↥cover := ⟨listed i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Bijective order := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem threshold : NaturalThreshold cover := by
  change ∃ w q, _
  refine ⟨weights, 13, ?_⟩
  unfold winning
  decide +kernel

private def representatives : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]

private def asGroup (i : Fin 5) : ↥(groups cover) :=
  ⟨mask cover (representatives i), mem_image_of_mem _ (mem_univ _)⟩

private noncomputable def groupIndex : Fin 5 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel)

private theorem index_apply (i : Fin 5) : groupIndex i = asGroup i := rfl

private def lowLabels : Fin 5 → ℤ := ![1, 1, 1, 2, 1]
private def countCaps : Fin 5 → ℤ := ![2, 2, 2, 4, 2]

private theorem low_at_five : ∀ i, low cover 5 (asGroup i).val = lowLabels i := by
  decide +kernel

private theorem cap_at_five : ∀ i, groupCapacity 5 (asGroup i) = countCaps i := by
  decide +kernel

private def rowBits : Fin 4 → Fin 5 → Bool :=
  ![![true, true, false, false, false], ![true, false, true, false, false],
    ![false, true, true, true, true], ![true, false, false, true, false]]

private theorem member_eq : ∀ (j : Fin 4) (i : Fin 5),
    groupMember order j (asGroup i) = rowBits j i := by
  decide +kernel

private def score {R : Type*} [Ring R] (y : Fin 5 → R) : Fin 4 → R :=
  ![y 0 + y 1 - y 2 - y 3 - y 4, y 0 - y 1 + y 2 - y 3 - y 4,
    -y 0 + y 1 + y 2 + y 3 + y 4, y 0 - y 1 - y 2 + y 3 - y 4]

private theorem score_eq {R : Type*} [CommRing R] (y : Fin 5 → R) (j : Fin 4) :
    (∑ i, if groupMember order j (asGroup i) then y i else -y i) = score y j := by
  simp_rw [member_eq]
  fin_cases j <;> simp [rowBits, score, Fin.sum_univ_succ] <;> ring

private theorem real_row_eq (x : ↥(groups cover) → ℝ) (j : Fin 4) :
    originalRows (groupMember order) (rowOffset cover 5 fun i => (order i).val) x j =
      score (fun i => (lowLabels i : ℝ) + 2 * x (asGroup i)) j := by
  rw [real_row_labels, ← groupIndex.sum_comp, ← score_eq]
  apply sum_congr rfl
  intro i _
  change (if groupMember order j (asGroup i) then _ else _) = _
  rw [index_apply, low_at_five]

private theorem real_five : IsGreatest (realScores cover 5 order) (2 : ℝ) := by
  constructor
  · let count : Fin 5 → ℝ := ![2, 1 / 2, 1 / 2, 0, 0]
    let x (g : ↥(groups cover)) := count (groupIndex.symm g)
    refine ⟨x, ?_, fun j => ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := groupIndex.surjective g
      change 0 ≤ count (groupIndex.symm (groupIndex i)) ∧
        count (groupIndex.symm (groupIndex i)) ≤ (groupCapacity 5 (asGroup i) : ℝ)
      rw [Equiv.symm_apply_apply, cap_at_five]
      fin_cases i <;> norm_num [count, countCaps]
    · rw [real_row_eq]
      have labels (i : Fin 5) : (lowLabels i : ℝ) + 2 * x (asGroup i) =
          (![5, 2, 2, 2, 1] : Fin 5 → ℝ) i := by
        change (lowLabels i : ℝ) + 2 * count (groupIndex.symm (groupIndex i)) = _
        rw [Equiv.symm_apply_apply]
        fin_cases i <;> norm_num [lowLabels, count]
      simp_rw [labels]
      fin_cases j <;> norm_num [score]
  · rintro s ⟨x, box, rows⟩
    let y (i : Fin 5) := (lowLabels i : ℝ) + 2 * x (asGroup i)
    have h0 : s ≤ score y 0 := (real_row_eq x 0) ▸ rows 0
    have h1 : s ≤ score y 1 := (real_row_eq x 1) ▸ rows 1
    have h2 : s ≤ score y 2 := (real_row_eq x 2) ▸ rows 2
    have h3 : s ≤ score y 3 := (real_row_eq x 3) ▸ rows 3
    have high := (box (asGroup 0)).2
    rw [cap_at_five] at high
    norm_num [countCaps] at high
    have low := (box (asGroup 4)).1
    have hy0 : y 0 ≤ 5 := by norm_num [y, lowLabels]; linarith
    have hy4 : 1 ≤ y 4 := by norm_num [y, lowLabels]; linarith
    norm_num [score] at h0 h1 h2 h3
    linarith

private theorem grid_lower : achieves (groupedBest cover 5 order) 0 := by
  let labels : Fin 6 → ℤ := ![5, 1, 1, 1, 1, 1]
  refine grouped_grid_score_of_axis_labels cover 5 order complete.surjective 0 labels ?_ ?_
  · intro i
    fin_cases i <;> norm_num [labels, parityOK]
  · change ∀ S ∈ cover, 0 ≤ signedAxisScore S labels
    decide +kernel

private theorem grid_no_one : ¬ achieves (groupedBest cover 5 order) 1 := by
  intro achievable
  obtain ⟨labels, box, rowBounds⟩ :=
    (groupedBest_correct cover 5 order complete.surjective 1).mp achievable
  let y (i : Fin 5) := labels (asGroup i).val
  have bounds (j : Fin 4) : 1 ≤ score y j := by
    have raw := rowBounds (order j).val (order j).property
    rw [← Finset.sum_coe_sort, ← groupIndex.sum_comp] at raw
    simp_rw [index_apply] at raw
    change 1 ≤ ∑ i, (if (order j).val ∈ (asGroup i).val then 1 else -1) * y i at raw
    have signed :
        (∑ i, (if (order j).val ∈ (asGroup i).val then 1 else -1) * y i) =
          ∑ i, if groupMember order j (asGroup i) then y i else -y i := by
      apply sum_congr rfl
      intro i _
      by_cases h : (order j).val ∈ (asGroup i).val <;> simp [groupMember, h]
    rwa [signed, score_eq] at raw
  have residue (i : Fin 5) : (y i - lowLabels i) % 2 = 0 := by
    rw [← low_at_five]
    exact (box (asGroup i).val (asGroup i).property).2.2
  have p0 := residue 0
  have p1 := residue 1
  have p2 := residue 2
  have p3 := residue 3
  have p4 := residue 4
  norm_num [lowLabels] at p0 p1 p2 p3 p4
  have even (j : Fin 4) : score y j % 2 = 0 := by
    fin_cases j <;> norm_num [score] <;> omega
  have twice (j : Fin 4) : 2 ≤ score y j := by have := bounds j; have := even j; omega
  have h0 := twice 0
  have h1 := twice 1
  have h2 := twice 2
  have h3 := twice 3
  have high : y 0 ≤ 5 := (box (asGroup 0).val (asGroup 0).property).2.1
  have low : 1 ≤ y 4 := (box (asGroup 4).val (asGroup 4).property).1
  norm_num [score] at h0 h1 h2 h3
  omega

private theorem gap_five : floorGap cover order 5 = 1 := by
  obtain ⟨p, exactGrid, lower⟩ := grid_lower
  have upper : ¬ 1 ≤ p := fun h => grid_no_one ⟨p, exactGrid, h⟩
  have zero : p = 0 := by omega
  rw [floorGap, exactGrid, zero, real_five.csSup_eq]
  norm_num

/-- The six-axis physical period begins at odd radius one or earlier. -/
def claim : Prop := ∃ cut : ℕ, cut ≤ 1 ∧ PhysicalCutoff 6 cut

theorem refutes_first_odd_cutoff : ¬ claim := by
  rintro ⟨cut, early, cutoff⟩
  have regular : ∀ g, g ≠ asGroup 1 → (changes (groupMember order) g).card ≤ 2 := by
    decide +kernel
  have varies : ∃ i, groupMember order i (asGroup 1) ≠ groupMember order 0 (asGroup 1) :=
    ⟨1, by decide +kernel⟩
  have compare := (uniform_physical_cutoff_iff_finite_window 6 cut).mp cutoff
    cover 3 order (asGroup 1) threshold (by decide +kernel) (by decide +kernel)
    complete regular varies 1 early (by decide) (by decide)
  rw [gap_five, floorGap_at_radius_one cover order complete.surjective] at compare
  exact (by decide : (1 : ℤ) ≠ 0) compare

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisFirstOddComparisonRefutation
