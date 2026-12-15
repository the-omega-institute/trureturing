import NativeTransferBudget
import Mathlib.Analysis.Real.Sqrt
namespace NativeTransferGradient
open NativeTransferBudget Finset
noncomputable section

def base (i : Fin 16) : ℕ :=
  ([23,33,56,37,61,69,29,38,53,45,41,57,48,62,52,60] : List ℕ)[i.val]'(by exact i.isLt)

def lower (i : Fin 16) (j : ℕ) : ℤ :=
  if j = (triple i).1 ∨ j = (triple i).2.1 ∨ j = (triple i).2.2 then
    -10*((base i:ℤ)+1) else 17*(base i:ℤ)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem sums : ∀ j : Fin 4, 0 < ∑ i, lower i j.val := by decide

theorem positive (c x : Fin 16 → ℝ)
    (hc : ∀ i, (base i:ℝ) ≤ 10*(c i / x i^2) ∧
      10*(c i / x i^2) ≤ (base i:ℝ)+1) (j : Fin 4) :
    0 < grad (Real.sqrt 3) c x j.val := by
  have h : (17:ℝ)/10 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have t (i : Fin 16) : (lower i j.val : ℝ) ≤
      100*((-c i / x i^2)*slope (Real.sqrt 3) i j.val) := by
    obtain ⟨a,b⟩ := hc i
    have p : 0 ≤ c i / x i^2 := by linarith [Nat.cast_nonneg (α := ℝ) (base i)]
    unfold lower slope
    rw [neg_div]
    split <;> push_cast <;> linarith [mul_le_mul_of_nonneg_right h p]
  have u : 0 < ∑ i, (lower i j.val : ℝ) := by exact_mod_cast sums j
  unfold grad
  have v := u.trans_le (sum_le_sum (s := univ) (fun i _ => t i))
  rw [← mul_sum] at v
  linarith

#print axioms positive
end
end NativeTransferGradient
