import NativeDyadic

namespace NativeHopfPairWindow
open Finset NativeWords
noncomputable section

def pulse (a : ℕ) (d : ℝ) (i : ℕ) :=
  (if a = i then d else 0) - (if a+1 = i then d else 0)

def effect (a : ℕ) (d : ℝ) (m : ℕ) :=
  128 * ∑ i ∈ range m, pulse a d i

theorem prefix_eq (a m : ℕ) (d : ℝ) :
    effect a d m = if m = a+1 then 128*d else 0 := by
  simp only [effect,pulse,sum_sub_distrib,sum_ite_eq,mem_range]
  split_ifs <;> first | omega | ring

theorem row (a n h i : ℕ) (d : ℝ) :
    (∑ j ∈ range h, effect a d (n+i-j)) =
      if a+1 ≤ n+i ∧ n+i-(a+1) < h then 128*d else 0 := by
  by_cases ha : a+1 ≤ n+i
  · have e (j : ℕ) : n+i-j = a+1 ↔ n+i-(a+1) = j := by omega
    simp only [prefix_eq,e,sum_ite_eq,mem_range,ha,true_and]
  · have e (j : ℕ) : n+i-j ≠ a+1 := by omega
    simp [prefix_eq,e,ha]

theorem peak (a h : ℕ) (d : ℝ) (hh : 0 < h) :
    symmetricMean (effect a d) (a+1) h = 128*d/h := by
  have e (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ range h, effect a d (a+1+i-j)) = 128*d := by
    rw [row,ite_eq_left (by have := mem_range.mp hi; omega)]
  unfold symmetricMean
  rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem sharp (a n h : ℕ) (d : ℝ) (hh : 0 < h) :
    |symmetricMean (effect a d) n h| ≤ 128*|d|/h := by
  unfold symmetricMean
  rw [abs_div,abs_of_nonneg (sq_nonneg (h:ℝ))]
  have b : |∑ i ∈ range h, ∑ j ∈ range h, effect a d (n+i-j)| ≤
      ∑ _i ∈ range h, 128*|d| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [row]
    split
    · simp [abs_mul]
    · rw [abs_zero]
      positivity
  rw [sum_const,card_range,nsmul_eq_mul] at b
  apply (div_le_div_of_nonneg_right b (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

#print axioms prefix_eq
#print axioms row
#print axioms peak
#print axioms sharp
end
end NativeHopfPairWindow
