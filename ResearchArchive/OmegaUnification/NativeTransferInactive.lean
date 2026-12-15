import NativeTransferBudget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
namespace NativeTransferInactive
open NativeTransferBudget Finset
noncomputable section

theorem floor_bound (a b : ℝ) (h : a+b ≤ 1/5) (hp : 0 ≤ a+b) :
    13/20 ≤ 1 - Real.sqrt 3*(a+b) := by
  have t : Real.sqrt 3 ≤ 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [mul_le_mul_of_nonneg_right t hp]

theorem positive (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1/5)
    (i : Fin 16) : 13/20 ≤ budget (Real.sqrt 3) 0 a b i := by
  have t (j : ℕ) : -Real.sqrt 3 ≤ slope (Real.sqrt 3) i j := by
    unfold slope
    split <;> linarith [Real.sqrt_nonneg 3]
  simp only [budget,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  linarith [floor_bound a b h (add_nonneg ha hb),
    mul_le_mul_of_nonneg_right (t 4) ha,mul_le_mul_of_nonneg_right (t 5) hb]

def block (m : ℕ) (d : ℝ) (z : ℕ → ℝ) :=
  (∑ i ∈ range m, z i)^2 +
    (∑ j ∈ range m, ∑ i ∈ range j, (z i + 2*z j)^2) / d

theorem small (m : ℕ) (hm : m ≤ 3) (d : ℝ) (hd : 13/20 ≤ d) (z : ℕ → ℝ) :
    block m d z ≤ (279/13) * ∑ i ∈ range m, z i^2 := by
  have row (x y : ℝ) : (x+2*y)^2 ≤ 3*x^2+6*y^2 := by
    nlinarith [sq_nonneg (x-y)]
  have n0 := sq_nonneg (z 0)
  have n1 := sq_nonneg (z 1)
  have n2 := sq_nonneg (z 2)
  have h1 : (∑ i ∈ range m, z i)^2 ≤ 3 * ∑ i ∈ range m, z i^2 := by
    interval_cases m <;> norm_num [sum_range_succ] <;>
      nlinarith [sq_nonneg (z 0-z 1),sq_nonneg (z 1-z 2),sq_nonneg (z 0-z 2)]
  have h2 : (∑ j ∈ range m, ∑ i ∈ range j, (z i + 2*z j)^2) ≤
      12 * ∑ i ∈ range m, z i^2 := by
    interval_cases m <;> norm_num [sum_range_succ] <;>
      linarith [row (z 0) (z 1),row (z 0) (z 2),row (z 1) (z 2)]
  let t := ∑ i ∈ range m, z i^2
  have ht : 0 ≤ t := sum_nonneg fun i _ => sq_nonneg (z i)
  unfold block
  apply (add_le_add h1 (div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ d))).trans
  change 3*t+12*t/d ≤ (279/13)*t
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < d)]
  nlinarith [mul_le_mul_of_nonneg_right hd ht]

theorem inactive (m : ℕ) (hm : m ≤ 3) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ 1/5) (z : ℕ → ℝ) (hz : 0 < ∑ i ∈ range m, z i^2) :
    block m (1 - Real.sqrt 3*(a+b)) z < 22 * ∑ i ∈ range m, z i^2 :=
  (small m hm _ (floor_bound a b h (add_nonneg ha hb)) z).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num : (279:ℝ)/13 < 22) hz)

#print axioms inactive
#print axioms positive
#print axioms small
end
end NativeTransferInactive
