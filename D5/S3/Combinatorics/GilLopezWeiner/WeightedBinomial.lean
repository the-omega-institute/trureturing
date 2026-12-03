/- GID: D5/S3/Combinatorics/GilLopezWeiner/WeightedBinomial
   generality: G
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted binomial inversion over a commutative ring. -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace GilLopezWeiner

variable {R : Type*} [CommRing R]

/-- The weighted binomial transform, indexed by the number of added slots. -/
def weightedBinomial (w : R) (H : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), (n.choose i : R) * w ^ i * H (n - i)

private theorem choose_rectangle (n i j : ℕ) :
    n.choose i * (n - i).choose j = n.choose j * (n - j).choose i := by
  have hi := Nat.choose_mul (n := n) (Nat.le_add_right i j)
  have hj := Nat.choose_mul (n := n) (Nat.le_add_left j i)
  rw [show i + j - i = j by omega] at hi
  rw [show i + j - j = i by omega] at hj
  have hs := Nat.choose_symm (Nat.le_add_right i j)
  rw [show i + j - i = j by omega] at hs
  rw [← hi, ← hj, hs]

private theorem sum_triangle (n : ℕ) (F : ℕ → ℕ → R) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), F i j) =
      ∑ j ∈ range (n + 1), ∑ i ∈ range (n - j + 1), F i j := by
  have h (i : ℕ) (hi : i ∈ range (n + 1)) :
      range (n - i + 1) = (range (n + 1)).filter (fun j => i + j ≤ n) := by
    rw [mem_range] at hi
    ext j
    simp only [mem_range, mem_filter]
    omega
  calc
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), if i + j ≤ n then F i j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [h i hi, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [h j hj, sum_filter]
      simp only [Nat.add_comm]

private theorem alternatingChoose (m : ℕ) :
    (∑ i ∈ range (m + 1), (-1 : R) ^ i * (m.choose i : R)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, hm] using
      congrArg (fun x : ℤ => (x : R)) (Int.alternating_sum_range_choose_of_ne hm)

/-- The signed weighted transform recovers the original sequence over any commutative ring. -/
theorem weightedBinomial_inverse (w : R) (H : ℕ → R) (n : ℕ) :
    weightedBinomial (-w) (weightedBinomial w H) n = H n := by
  unfold weightedBinomial
  simp_rw [mul_sum]
  calc
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
        ((-1 : R) ^ i * ((n - j).choose i : R)) *
          ((n.choose j : R) * w ^ (n - j) * H j) := by
      apply sum_congr rfl
      intro i hi
      conv_lhs => rw [← sum_range_reflect (n := n - i + 1)]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hi hj
      have hc := congrArg (fun x : ℕ => (x : R)) (choose_rectangle n i j)
      push_cast at hc
      rw [show n - i + 1 - 1 - j = n - i - j by omega,
        show n - i - (n - i - j) = j by omega, Nat.choose_symm (show j ≤ n - i by omega),
        neg_eq_neg_one_mul, mul_pow]
      rw [show n - j = i + (n - i - j) by omega, pow_add] at *
      linear_combination ((-1 : R) ^ i * w ^ i * w ^ (n - i - j) * H j) * hc
    _ = ∑ j ∈ range (n + 1),
        (if n - j = 0 then 1 else 0) * ((n.choose j : R) * w ^ (n - j) * H j) := by
      rw [sum_triangle]
      apply sum_congr rfl
      intro j hj
      rw [← sum_mul, alternatingChoose]
    _ = H n := by
      rw [sum_eq_single n]
      · simp
      · intro j hj hne
        rw [mem_range] at hj
        have hsub : n - j ≠ 0 := by omega
        simp [hsub]
      · simp


end GilLopezWeiner
