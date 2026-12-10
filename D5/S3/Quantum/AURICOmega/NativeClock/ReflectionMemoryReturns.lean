/- GID: D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Correlated reflections give affine return gaps and an optimal preparation bit. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Quaternion

/-!
# Reflection memory and return tests

The finite input is the positive two-clock histogram of the first 10,000 rows
of Odlyzko's zeros1 table. The source certificate fixes the table hash and
checks both signed bin assignments by interval arithmetic. Here the histogram
is explicit input to the exact integer and rational matrix calculations.
-/

open Matrix
open scoped BigOperators Quaternion

namespace D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

theorem reflected_means {A : Type*} [Ring A] [Algebra ℝ A]
    (S D : A) (correlation : ℝ) :
    (1 / 2 : ℝ) • ((S + D) + (S - D)) = S ∧
    ((1 + correlation) / 4) • ((S + D) * (S + D) + (S - D) * (S - D)) +
      ((1 - correlation) / 4) • ((S + D) * (S - D) + (S - D) * (S + D)) =
      S * S + correlation • (D * D) := by
  constructor
  · module
  · simp only [add_mul, sub_mul, mul_add, mul_sub]
    module

private theorem sum_abs_eq_iff_uniform_sign {ι : Type*} (s : Finset ι) (value : ι → ℝ) :
    |∑ i ∈ s, value i| = ∑ i ∈ s, |value i| ↔
      (∀ i ∈ s, 0 ≤ value i) ∨ (∀ i ∈ s, value i ≤ 0) := by
  constructor
  · intro equality
    rcases le_total 0 (∑ i ∈ s, value i) with positive | negative
    · left
      rw [abs_of_nonneg positive] at equality
      intro i member
      have term := (Finset.sum_eq_sum_iff_of_le (fun j _ => le_abs_self (value j))).mp
        equality i member
      exact term.trans_ge (abs_nonneg _)
    · right
      rw [abs_of_nonpos negative, ← Finset.sum_neg_distrib] at equality
      intro i member
      have term := (Finset.sum_eq_sum_iff_of_le (fun j _ => neg_le_abs (value j))).mp
        equality i member
      exact neg_nonneg.mp (term.trans_ge (abs_nonneg _))
  · rintro (positive | negative)
    · rw [abs_of_nonneg (Finset.sum_nonneg positive)]
      exact Finset.sum_congr rfl (fun i member => (abs_of_nonneg (positive i member)).symm)
    · rw [abs_of_nonpos (Finset.sum_nonpos negative), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i member => (abs_of_nonpos (negative i member)).symm)

noncomputable def partitionGain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) : ℝ :=
  |∑ j ∈ s, f j| + |∑ j ∈ sᶜ, f j|

private theorem partitionGain_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) :
    partitionGain f s ≤ ∑ j, |f j| := by
  unfold partitionGain
  apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans_eq
  exact Finset.sum_add_sum_compl s _

private theorem partitionGain_eq_iff_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) (nonzero : ∀ i, f i ≠ 0)
    (positive : ∃ i, 0 < f i) (negative : ∃ i, f i < 0) :
    partitionGain f s = ∑ i, |f i| ↔
      s = Finset.univ.filter (fun i => 0 < f i) ∨
      s = Finset.univ.filter (fun i => f i < 0) := by
  classical
  constructor
  · intro eq
    unfold partitionGain at eq
    rw [← Finset.sum_add_sum_compl s (fun i => |f i|)] at eq
    have le1 : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    have le2 : |∑ i ∈ sᶜ, f i| ≤ ∑ i ∈ sᶜ, |f i| := Finset.abs_sum_le_sum_abs _ _
    have g1 := (sum_abs_eq_iff_uniform_sign s f).mp (by linarith)
    have g2 := (sum_abs_eq_iff_uniform_sign sᶜ f).mp (by linarith)
    rcases g1 with g1|g1 <;> rcases g2 with g2|g2
    · obtain ⟨i, neg⟩ := negative
      by_cases h : i ∈ s
      · exact (not_le_of_gt neg (g1 i h)).elim
      · exact (not_le_of_gt neg (g2 i (Finset.mem_compl.mpr h))).elim
    · left
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_le_of_ne (g1 i h) (nonzero i).symm
      · intro h
        by_contra hm
        exact (not_le_of_gt h) (g2 i (Finset.mem_compl.mpr hm))
    · right
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_le_of_ne (g1 i h) (nonzero i)
      · intro h
        by_contra hm
        exact (not_le_of_gt h) (g2 i (Finset.mem_compl.mpr hm))
    · obtain ⟨i, pos⟩ := positive
      by_cases h : i ∈ s
      · exact (not_le_of_gt pos (g1 i h)).elim
      · exact (not_le_of_gt pos (g2 i (Finset.mem_compl.mpr h))).elim
  · rintro (rfl|rfl)
    · unfold partitionGain
      rw [(sum_abs_eq_iff_uniform_sign _ _).mpr (Or.inl fun i hi =>
        (Finset.mem_filter.mp hi).2.le)]
      rw [(sum_abs_eq_iff_uniform_sign _ _).mpr (Or.inr fun i hi =>
        le_of_not_gt (fun h => (Finset.mem_compl.mp hi)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))]
      exact Finset.sum_add_sum_compl _ _
    · unfold partitionGain
      rw [(sum_abs_eq_iff_uniform_sign _ _).mpr (Or.inr fun i hi =>
        (Finset.mem_filter.mp hi).2.le)]
      rw [(sum_abs_eq_iff_uniform_sign _ _).mpr (Or.inl fun i hi =>
        le_of_not_gt (fun h => (Finset.mem_compl.mp hi)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))]
      exact Finset.sum_add_sum_compl _ _

private def intercept : Fin 12 → ℚ :=
  ![185647/100000000, -84623/100000000, 15307/100000000, -114563/100000000, -72101/50000000, 251181/200000000, 130953/200000000, -27191/50000000, -188951/200000000, 18593/10000000, 1559/10000000, -188951/200000000]

private def slope : Fin 12 → ℚ :=
  ![1457/100000000, 151/20000000, 1457/100000000, 151/20000000, 521/100000000, 643/200000000, 67/40000000, 377/100000000, 587/200000000, 351/100000000, 527/100000000, 587/200000000]

def positiveLabels : Finset (Fin 12) := {0, 2, 5, 6, 9, 10}

noncomputable def difference (c : ℝ) (i : Fin 12) : ℝ :=
  (intercept i : ℝ) - c * (slope i : ℝ)

private theorem positive_margin (i : Fin 12) (h : i ∈ positiveLabels) :
    0 < slope i ∧ slope i < intercept i := by
  fin_cases i <;> norm_num [positiveLabels, slope, intercept] at *

private theorem negative_margin (i : Fin 12) (h : i ∉ positiveLabels) :
    0 < slope i ∧ intercept i < -slope i := by
  fin_cases i <;> norm_num [positiveLabels, slope, intercept] at *

private theorem difference_sign (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) (i : Fin 12) :
    (0 < difference c i ↔ i ∈ positiveLabels) ∧
    (difference c i < 0 ↔ i ∉ positiveLabels) := by
  by_cases member : i ∈ positiveLabels
  · obtain ⟨spos, margin⟩ := positive_margin i member
    have spos' : (0 : ℝ) < (slope i : ℝ) := by exact_mod_cast spos
    have mm : (slope i : ℝ) < (intercept i : ℝ) := by exact_mod_cast margin
    have bound := mul_le_mul_of_nonneg_right hi spos'.le
    have pos : 0 < difference c i := by
      unfold difference
      linarith
    simp [member, pos, not_lt_of_ge pos.le]
  · obtain ⟨spos, margin⟩ := negative_margin i member
    have spos' : (0 : ℝ) < (slope i : ℝ) := by exact_mod_cast spos
    have mm : (intercept i : ℝ) < -(slope i : ℝ) := by exact_mod_cast margin
    have bound := mul_le_mul_of_nonneg_right lo spos'.le
    have neg : difference c i < 0 := by
      unfold difference
      linarith
    simp [member, neg, not_lt_of_ge neg.le]

private theorem label_gain (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    (∑ i, |difference c i|) = (590131 - 643 * c) / 50000000 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change |difference c 0| + (|difference c 1| + (|difference c 2| + (|difference c 3| + (|difference c 4| + (|difference c 5| + (|difference c 6| + (|difference c 7| + (|difference c 8| + (|difference c 9| + (|difference c 10| + (|difference c 11|))))))))))) = _
  rw [abs_of_pos ((difference_sign c lo hi 0).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 1).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 2).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 3).2.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 4).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 5).1.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 6).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 7).2.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 8).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 9).1.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 10).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 11).2.mpr (by decide))]
  norm_num [difference, intercept, slope, Fin.succ, Fin.castSucc]
  <;> ring

private theorem one_bit_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (labels : Finset (Fin 12)) :
    (1/2 : ℝ) + partitionGain (difference c) labels / 24 ≤
      1/2 + (590131 - 643*c)/1200000000 ∧
    ((1/2 : ℝ) + partitionGain (difference c) labels / 24 =
      1/2 + (590131 - 643*c)/1200000000 ↔
      labels = positiveLabels ∨ labels = positiveLabelsᶜ) := by
  have gain := label_gain c lo hi
  have upper := partitionGain_le (difference c) labels
  have exactScore : partitionGain (difference c) labels = ∑ i, |difference c i| ↔
      (1/2 : ℝ) + partitionGain (difference c) labels / 24 =
        1/2 + (590131 - 643*c)/1200000000 := by
    rw [gain]
    constructor <;> intro h <;> linarith
  have nz (i : Fin 12) : difference c i ≠ 0 := by
    by_cases member : i ∈ positiveLabels
    · exact ((difference_sign c lo hi i).1.mpr member).ne'
    · exact ((difference_sign c lo hi i).2.mpr member).ne
  have pos : ∃ i, 0 < difference c i :=
    ⟨0, (difference_sign c lo hi 0).1.mpr (by decide)⟩
  have neg : ∃ i, difference c i < 0 :=
    ⟨1, (difference_sign c lo hi 1).2.mpr (by decide)⟩
  have posSet : Finset.univ.filter (fun i => 0 < difference c i) = positiveLabels := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (difference_sign c lo hi i).1
  have negSet : Finset.univ.filter (fun i => difference c i < 0) = positiveLabelsᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact (difference_sign c lo hi i).2
  refine ⟨by linarith, exactScore.symm.trans ?_⟩
  simpa only [posSet, negSet] using
    partitionGain_eq_iff_sign (difference c) labels nz pos neg

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def counts : Matrix (Fin 8) (Fin 8) ℤ :=
  !![82, 131, 131, 127, 143, 143, 133, 74;
    124, 168, 188, 190, 182, 172, 165, 122;
    128, 182, 180, 202, 186, 180, 182, 123;
    127, 179, 187, 183, 185, 196, 169, 127;
    128, 181, 189, 190, 190, 174, 181, 133;
    128, 171, 184, 186, 190, 184, 172, 132;
    125, 166, 189, 180, 189, 186, 163, 118;
    79, 122, 140, 147, 141, 139, 133, 79]

private def rotations : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 1, 0;
    0, 0, 1;
    1, 0, 0], !![0, 0, (-1);
    1, 0, 0;
    0, (-1), 0], !![0, 0, 1;
    (-1), 0, 0;
    0, (-1), 0], !![0, (-1), 0;
    0, 0, 1;
    (-1), 0, 0], !![0, 0, (-1);
    (-1), 0, 0;
    0, 1, 0], !![0, (-1), 0;
    0, 0, (-1);
    1, 0, 0], !![0, 1, 0;
    0, 0, (-1);
    (-1), 0, 0], !![0, 0, 1;
    1, 0, 0;
    0, 1, 0]]

private def leftNumerator : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, (-420), (-334);
    (-438), 0, (-346);
    (-358), (-328), 0]

private def rightNumerator : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, (-560), (-410);
    (-586), 0, (-346);
    (-408), (-374), 0]

private def jointNumerator : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 20, (-22), 0, (-18), (-20);
    0, 0, 0, (-26), 0, (-14), 4, 0, (-18);
    0, 0, 0, 8, (-6), 0, (-10), 4, 0;
    0, (-20), 30, 0, 0, 0, 0, 10, (-26);
    (-34), 0, 0, 0, 0, 0, 30, 0, (-36);
    24, 6, 0, 0, 0, 0, 14, (-18), 0;
    0, 36, (-16), 0, 16, 12, 0, 0, 0;
    20, 0, (-10), (-4), 0, (-28), 0, 0, 0;
    (-20), 24, 0, 4, 16, 0, 0, 0, 0]

private def coordinates : Matrix (Fin 12) (Fin 9) ℤ :=
  !![1, 0, 0, 0, 1, 0, 0, 0, 1;
    1, 0, 0, 0, (-1), 0, 0, 0, (-1);
    (-1), 0, 0, 0, 1, 0, 0, 0, (-1);
    (-1), 0, 0, 0, (-1), 0, 0, 0, 1;
    0, 1, 0, 0, 0, 1, 1, 0, 0;
    0, 0, (-1), 1, 0, 0, 0, (-1), 0;
    0, 0, 1, (-1), 0, 0, 0, (-1), 0;
    0, (-1), 0, 0, 0, 1, (-1), 0, 0;
    0, 0, (-1), (-1), 0, 0, 0, 1, 0;
    0, (-1), 0, 0, 0, (-1), 1, 0, 0;
    0, 1, 0, 0, 0, (-1), (-1), 0, 0;
    0, 0, 1, 1, 0, 0, 0, 1, 0]

private def major (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩

private def minor (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩

private theorem counts_sum : (∑ a : Fin 8, ∑ b : Fin 8, counts a b) = 10000 := by decide

private theorem left_from_counts : ∀ i j,
    leftNumerator i j = ∑ a : Fin 8, ∑ b : Fin 8, counts a b * rotations a i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem right_from_counts : ∀ i j,
    rightNumerator i j = ∑ a : Fin 8, ∑ b : Fin 8, counts a b * rotations b i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem joint_from_counts : ∀ i j,
    jointNumerator i j = ∑ a : Fin 8, ∑ b : Fin 8,
      counts a b * rotations a (major i) (major j) * rotations b (minor i) (minor j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def symNumerator {n : Type} (M : Matrix n n ℤ) : Matrix n n ℤ := M + Mᵀ
private def skewNumerator {n : Type} (M : Matrix n n ℤ) : Matrix n n ℤ := M - Mᵀ

private def quadratic (M : Matrix (Fin 9) (Fin 9) ℤ) (i : Fin 12) : ℤ :=
  dotProduct (coordinates i) (M *ᵥ coordinates i)

private theorem intercept_from_blocks : ∀ i : Fin 12,
    intercept i =
      ((quadratic (symNumerator jointNumerator * symNumerator jointNumerator -
        (20000 : ℤ) • symNumerator jointNumerator) i : ℤ) : ℚ) / 1600000000 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem slope_from_blocks : ∀ i : Fin 12,
    slope i =
      ((-quadratic (skewNumerator jointNumerator * skewNumerator jointNumerator) i : ℤ) : ℚ) /
        1600000000 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def axis (k : Fin 3) : ℍ[ℤ] :=
  ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] k

private def sign (i : Fin 8) (weight : ℕ) : ℤ :=
  if i.val / weight % 2 = 0 then -1 else 1

private def ray (i : Fin 12) : ℍ[ℤ] :=
  if small : i.val < 4 then
    ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]
      ⟨i.val, small⟩
  else
    let j : Fin 8 := ⟨i.val - 4, by omega⟩
    ⟨1, sign j 4, sign j 2, sign j 1⟩

private def dot (q r : ℍ[ℤ]) : ℤ :=
  q.re*r.re + q.imI*r.imI + q.imJ*r.imJ + q.imK*r.imK

private theorem coordinates_from_rays : ∀ (i : Fin 12) (j : Fin 9),
    coordinates i j * dot (ray i) (ray i) =
      dot (ray i) (axis (major j) * ray i * star (axis (minor j))) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def startCoeff {n : Type} [Fintype n] (M : Matrix n n ℤ) : ℤ :=
  (symNumerator M * symNumerator M - (20000 : ℤ) • symNumerator M).trace

private def memoryCoeff {n : Type} [Fintype n] (M : Matrix n n ℤ) : ℤ :=
  (skewNumerator M * skewNumerator M).trace

private theorem bell_start :
    startCoeff leftNumerator + startCoeff rightNumerator + startCoeff jointNumerator =
      8367568 := by decide +kernel

private theorem bell_memory :
    memoryCoeff leftNumerator + memoryCoeff rightNumerator + memoryCoeff jointNumerator =
      -34480 := by decide +kernel

private theorem ray_start : startCoeff jointNumerator = 27280 := by decide +kernel
private theorem ray_memory : memoryCoeff jointNumerator = -29104 := by decide +kernel

noncomputable def bellDifference (c : ℝ) : ℝ :=
  ((↑(startCoeff leftNumerator + startCoeff rightNumerator + startCoeff jointNumerator) : ℝ) +
    c * ↑(memoryCoeff leftNumerator + memoryCoeff rightNumerator + memoryCoeff jointNumerator)) /
      (16 * 400000000)

noncomputable def rayMeanDifference (c : ℝ) : ℝ := (∑ i, difference c i) / 12

theorem bell_difference (c : ℝ) :
    bellDifference c = (522973 - 2155*c)/400000000 := by
  rw [bellDifference, bell_start, bell_memory]
  push_cast
  ring

private theorem mean_start : (∑ i, intercept i) = (341 : ℚ) / 5000000 := by
  decide +kernel

private theorem mean_memory : (∑ i, slope i) = (1819 : ℚ) / 25000000 := by
  decide +kernel

theorem ray_mean_difference (c : ℝ) :
    rayMeanDifference c = (1705 - 1819*c)/300000000 := by
  simp only [rayMeanDifference, difference, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Rat.cast_sum, mean_start, mean_memory]
  push_cast
  ring

private theorem mean_matches_joint_trace (c : ℝ) :
    rayMeanDifference c = ((↑(startCoeff jointNumerator) : ℝ) +
      c * ↑(memoryCoeff jointNumerator)) / (12 * 400000000) := by
  rw [ray_mean_difference, ray_start, ray_memory]
  push_cast
  ring

theorem only_average_cancellation (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    0 < bellDifference c ∧ (rayMeanDifference c = 0 ↔ c = 1705/1819) ∧
      ∀ i, difference c i ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bell_difference]
    apply div_pos
    · linarith
    · norm_num
  · rw [ray_mean_difference]
    constructor <;> intro h <;> linarith
  · intro i
    by_cases member : i ∈ positiveLabels
    · exact ((difference_sign c lo hi i).1.mpr member).ne'
    · exact ((difference_sign c lo hi i).2.mpr member).ne

theorem advantages_at_cancellation :
    bellDifference (1705/1819) = 236903403/181900000000 ∧
    difference (1705/1819) 0 = 83801927/45475000000 ∧
    (590131 - 643*(1705/1819 : ℝ))/1200000000 = 178725329/363800000000 := by
  rw [bell_difference]
  norm_num [difference, intercept, slope]

private def outcomePayoff (mass first second : ℝ) (returned absent : Bool) : ℝ :=
  (if returned then second else first) +
    (if absent then mass - second else mass - first)

private theorem payoff_le (mass first second : ℝ) (returned absent : Bool) :
    outcomePayoff mass first second returned absent ≤ mass + |second - first| := by
  cases returned <;> cases absent <;> simp only [outcomePayoff, Bool.false_eq_true,
    ↓reduceIte] <;> linarith [le_abs_self (second - first), neg_le_abs (second - first), abs_nonneg (second - first)]

private theorem payoff_attained (mass first second : ℝ) :
    ∃ returned absent, outcomePayoff mass first second returned absent =
      mass + |second - first| := by
  by_cases h : first ≤ second
  · refine ⟨true, false, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp [outcomePayoff]
    ring
  · refine ⟨false, true, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    simp [outcomePayoff]
    ring

noncomputable def twoClassSuccess (p1 p2 : Fin 12 → ℝ) (labels : Finset (Fin 12))
    (acceptDepthTwo : Bool → Bool → Bool) : ℝ :=
  (outcomePayoff labels.card (∑ i ∈ labels, p1 i) (∑ i ∈ labels, p2 i)
      (acceptDepthTwo true true) (acceptDepthTwo true false) +
    outcomePayoff labelsᶜ.card (∑ i ∈ labelsᶜ, p1 i) (∑ i ∈ labelsᶜ, p2 i)
      (acceptDepthTwo false true) (acceptDepthTwo false false)) / 24

private theorem twoClassSuccess_optimum (p1 p2 : Fin 12 → ℝ) (labels : Finset (Fin 12)) :
    let optimum := 1/2 + partitionGain (fun i => p2 i-p1 i) labels / 24
    (∀ decoder, twoClassSuccess p1 p2 labels decoder ≤ optimum) ∧
      ∃ decoder, twoClassSuccess p1 p2 labels decoder = optimum := by
  have total : (labels.card : ℝ) + labelsᶜ.card = 12 := by
    exact_mod_cast (show labels.card + labelsᶜ.card = 12 by
      simpa using Finset.card_add_card_compl labels)
  have formula :
      ((labels.card : ℝ) + |(∑ i ∈ labels, p2 i) - ∑ i ∈ labels, p1 i| +
        (labelsᶜ.card + |(∑ i ∈ labelsᶜ, p2 i) - ∑ i ∈ labelsᶜ, p1 i|)) / 24 =
      1/2 + partitionGain (fun i => p2 i-p1 i) labels / 24 := by
    unfold partitionGain
    simp_rw [Finset.sum_sub_distrib]
    linarith
  constructor
  · intro decoder
    unfold twoClassSuccess
    rw [← formula]
    exact div_le_div_of_nonneg_right (add_le_add (payoff_le ..) (payoff_le ..)) (by norm_num)
  · obtain ⟨a,b,ab⟩ := payoff_attained labels.card (∑ i ∈ labels, p1 i) (∑ i ∈ labels, p2 i)
    obtain ⟨c,d,cd⟩ := payoff_attained labelsᶜ.card (∑ i ∈ labelsᶜ, p1 i) (∑ i ∈ labelsᶜ, p2 i)
    refine ⟨fun label outcome =>
      if label then (if outcome then a else b) else (if outcome then c else d), ?_⟩
    simpa only [twoClassSuccess, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ab, cd] using formula

theorem experiment_two_class_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (p1 p2 : Fin 12 → ℝ) (observed : ∀ i, p2 i - p1 i = difference c i)
    (labels : Finset (Fin 12)) :
    (∀ decoder, twoClassSuccess p1 p2 labels decoder ≤ 1/2 + (590131 - 643 * c)/1200000000) ∧
    ((∃ decoder, twoClassSuccess p1 p2 labels decoder = 1/2 + (590131 - 643 * c)/1200000000) ↔
      labels = positiveLabels ∨ labels = positiveLabelsᶜ) := by
  have eq : (fun i => p2 i-p1 i) = difference c := funext observed
  have split := twoClassSuccess_optimum p1 p2 labels
  dsimp only at split
  rw [eq] at split
  obtain ⟨upper, classify⟩ := one_bit_optimum c lo hi labels
  refine ⟨fun decoder => (split.1 decoder).trans upper, ?_⟩
  constructor
  · rintro ⟨decoder, reaches⟩
    exact classify.mp (le_antisymm upper (reaches ▸ split.1 decoder))
  · intro optimal
    obtain ⟨decoder, attainment⟩ := split.2
    exact ⟨decoder, attainment.trans (classify.mpr optimal)⟩

noncomputable def fullLabelSuccess (p1 p2 : Fin 12 → ℝ)
    (acceptDepthTwo : Fin 12 → Bool → Bool) : ℝ :=
  (∑ i, outcomePayoff 1 (p1 i) (p2 i) (acceptDepthTwo i true) (acceptDepthTwo i false)) / 24

theorem experiment_full_label_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (p1 p2 : Fin 12 → ℝ) (observed : ∀ i, p2 i - p1 i = difference c i) :
    let optimum := 1/2 + (590131 - 643*c)/1200000000
    (∀ decoder, fullLabelSuccess p1 p2 decoder ≤ optimum) ∧
      ∃ decoder, fullLabelSuccess p1 p2 decoder = optimum := by
  have formula : (∑ i : Fin 12, (1 + |p2 i - p1 i|)) / 24 =
      1/2 + (590131 - 643*c)/1200000000 := by
    simp_rw [observed]
    rw [Finset.sum_add_distrib, label_gain c lo hi]
    norm_num
    ring
  constructor
  · intro decoder
    unfold fullLabelSuccess
    rw [← formula]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => payoff_le 1 (p1 i) (p2 i)
        (decoder i true) (decoder i false)) (by norm_num)
  · classical
    choose r a h using fun i : Fin 12 => payoff_attained 1 (p1 i) (p2 i)
    refine ⟨fun label outcome => if outcome then r label else a label, ?_⟩
    unfold fullLabelSuccess
    simp only [Bool.true_eq, Bool.false_eq_true, ↓reduceIte, h]
    exact formula

end D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
