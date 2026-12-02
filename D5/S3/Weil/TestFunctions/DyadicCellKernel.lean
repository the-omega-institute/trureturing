/- GID: D5/S3/Weil/TestFunctions/DyadicCellKernel
   generality: G
   mirror-B: D5/B/S3/Weil/TestFunctions/DyadicCellKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify the kernel of dyadic geometric cell matrices minus the identity. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic geometric cell matrices minus the identity have a nonzero kernel exactly in sizes one modulo four. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Weil.TestFunctions.DyadicCellKernel

open Finset
noncomputable section

/-- The geometric cell matrix, including its unit diagonal, acting on the first `N` coordinates. -/
def dyadicToeplitz (q : ℝ) (N : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range N, q ^ (Nat.dist i j) * x j

private theorem first_coefficient (q : ℝ) (j : ℕ) :
    q ^ Nat.dist 0 j - q * q ^ Nat.dist 1 j =
      if j = 0 then 1 - q ^ 2 else 0 := by
  by_cases hj : j = 0
  · subst j
    norm_num [Nat.dist]
    ring
  · have hj1 : 1 ≤ j := by omega
    rw [ite_eq_right hj, Nat.dist_zero_left, Nat.dist_eq_sub_of_le hj1]
    have he : j = (j - 1) + 1 := by omega
    conv_lhs => lhs; rw [he, pow_succ]
    ring

private theorem last_coefficient (q : ℝ) (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    q ^ Nat.dist m j - q * q ^ Nat.dist (m - 1) j =
      if j = m then 1 - q ^ 2 else 0 := by
  by_cases he : j = m
  · subst j
    rw [ite_eq_left rfl, Nat.dist_self]
    have hd : Nat.dist (m - 1) m = 1 := by unfold Nat.dist; omega
    rw [hd]
    ring
  · have hj' : j ≤ m - 1 := by omega
    rw [ite_eq_right he, Nat.dist_eq_sub_of_le_right hj,
      Nat.dist_eq_sub_of_le_right hj']
    have hd : m - j = (m - 1 - j) + 1 := by omega
    rw [hd, pow_succ]
    ring

private theorem middle_coefficient (q : ℝ) (k j : ℕ) :
    (1 + q ^ 2) * q ^ Nat.dist (k + 1) j -
      q * q ^ Nat.dist k j - q * q ^ Nat.dist (k + 2) j =
      if j = k + 1 then 1 - q ^ 2 else 0 := by
  by_cases hj : j = k + 1
  · subst j
    have h0 : Nat.dist k (k + 1) = 1 := by unfold Nat.dist; omega
    have h1 : Nat.dist (k + 2) (k + 1) = 1 := by unfold Nat.dist; omega
    rw [ite_eq_left rfl, Nat.dist_self, h0, h1]
    ring
  · rw [ite_eq_right hj]
    rcases le_or_gt j k with hjk | hkj
    · rw [Nat.dist_eq_sub_of_le_right (by omega : j ≤ k + 1),
        Nat.dist_eq_sub_of_le_right hjk,
        Nat.dist_eq_sub_of_le_right (by omega : j ≤ k + 2)]
      have h1 : k + 1 - j = (k - j) + 1 := by omega
      have h2 : k + 2 - j = (k - j) + 2 := by omega
      rw [h1, h2, pow_add, pow_add]
      ring
    · have hjk2 : k + 2 ≤ j := by omega
      rw [Nat.dist_eq_sub_of_le (by omega : k + 1 ≤ j),
        Nat.dist_eq_sub_of_le (by omega : k ≤ j),
        Nat.dist_eq_sub_of_le hjk2]
      have h1 : j - (k + 1) = (j - (k + 2)) + 1 := by omega
      have h2 : j - k = (j - (k + 2)) + 2 := by omega
      rw [h1, h2, pow_add, pow_add]
      ring

private theorem toeplitz_first (q : ℝ) (N : ℕ) (hN : 2 ≤ N) (x : ℕ → ℝ) :
    dyadicToeplitz q N x 0 - q * dyadicToeplitz q N x 1 =
      (1 - q ^ 2) * x 0 := by
  unfold dyadicToeplitz
  calc
    _ = ∑ j ∈ range N,
        (q ^ Nat.dist 0 j - q * q ^ Nat.dist 1 j) * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j ∈ range N, if j = 0 then (1 - q ^ 2) * x j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [first_coefficient]
      split_ifs <;> simp
    _ = _ := by simp [show 0 < N by omega]

private theorem toeplitz_last (q : ℝ) (N : ℕ) (hN : 2 ≤ N) (x : ℕ → ℝ) :
    dyadicToeplitz q N x (N - 1) - q * dyadicToeplitz q N x (N - 2) =
      (1 - q ^ 2) * x (N - 1) := by
  unfold dyadicToeplitz
  calc
    _ = ∑ j ∈ range N,
        (q ^ Nat.dist (N - 1) j - q * q ^ Nat.dist (N - 2) j) * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j ∈ range N, if j = N - 1 then (1 - q ^ 2) * x j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hj' : j ≤ N - 1 := by omega
      have he : N - 2 = (N - 1) - 1 := by omega
      rw [he, last_coefficient q (N - 1) j (by omega) hj']
      split_ifs <;> simp
    _ = _ := by simp [show N - 1 < N by omega]

private theorem toeplitz_middle (q : ℝ) (N k : ℕ) (hk : k + 2 < N) (x : ℕ → ℝ) :
    (1 + q ^ 2) * dyadicToeplitz q N x (k + 1) -
      q * dyadicToeplitz q N x k - q * dyadicToeplitz q N x (k + 2) =
      (1 - q ^ 2) * x (k + 1) := by
  unfold dyadicToeplitz
  calc
    _ = ∑ j ∈ range N,
        ((1 + q ^ 2) * q ^ Nat.dist (k + 1) j -
          q * q ^ Nat.dist k j - q * q ^ Nat.dist (k + 2) j) * x j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j ∈ range N, if j = k + 1 then (1 - q ^ 2) * x j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [middle_coefficient]
      split_ifs <;> simp
    _ = _ := by simp [show k + 1 < N by omega]

private theorem tridiagonal_kernel_zero (q : ℝ) (hq : q ^ 2 = 1 / 2)
    (N : ℕ) (hN : 2 ≤ N) (y : ℕ → ℝ)
    (hfirst : y 0 - q * y 1 = 0)
    (hmiddle : ∀ k, k + 2 < N →
      (1 + q ^ 2) * y (k + 1) - q * y k - q * y (k + 2) = 0)
    (hlast : y (N - 1) - q * y (N - 2) = 0) :
    ∀ j, j < N → y j = 0 := by
  have hqabs : |q| ^ 2 = (1 / 2 : ℝ) := by simpa only [sq_abs] using hq
  have hq1 : |q| < 1 := by nlinarith [abs_nonneg q]
  have hq34 : |q| < 3 / 4 := by nlinarith [abs_nonneg q]
  have hdiag : 2 * |q| < 1 + q ^ 2 := by rw [hq]; linarith
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (range N) (fun i => |y i|)
    ⟨0, by simp [show 0 < N by omega]⟩
  have hmax' (j : ℕ) (hj : j < N) : |y j| ≤ |y i| :=
    hmax j (Finset.mem_range.mpr hj)
  have hiN : i < N := Finset.mem_range.mp hi
  have hi0 : |y i| ≤ 0 := by
    by_cases hiz : i = 0
    · subst i
      have he : |y 0| = |q| * |y 1| := by
        rw [show y 0 = q * y 1 by linarith, abs_mul]
      have hbound := mul_le_mul_of_nonneg_left (hmax' 1 (by omega)) (abs_nonneg q)
      nlinarith [abs_nonneg (y 0)]
    · by_cases hil : i = N - 1
      · subst i
        have he : |y (N - 1)| = |q| * |y (N - 2)| := by
          rw [show y (N - 1) = q * y (N - 2) by linarith, abs_mul]
        have hbound := mul_le_mul_of_nonneg_left (hmax' (N - 2) (by omega))
          (abs_nonneg q)
        nlinarith [abs_nonneg (y (N - 1))]
      · let k := i - 1
        have hik : i = k + 1 := by dsimp [k]; omega
        have hk : k + 2 < N := by dsimp [k]; omega
        have he : (1 + q ^ 2) * y i = q * y k + q * y (k + 2) := by
          have hh := hmiddle k hk
          rw [← hik] at hh
          linarith
        have hab : (1 + q ^ 2) * |y i| ≤ |q| * (|y k| + |y (k + 2)|) := by
          calc
            _ = |(1 + q ^ 2) * y i| := by
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 + q ^ 2 by positivity)]
            _ = |q * y k + q * y (k + 2)| := by rw [he]
            _ ≤ _ := by
              simpa only [abs_mul, mul_add] using
                abs_add_le (q * y k) (q * y (k + 2))
        have hbound := mul_le_mul_of_nonneg_left
          (add_le_add (hmax' k (by omega)) (hmax' (k + 2) hk)) (abs_nonneg q)
        nlinarith [abs_nonneg (y i)]
  intro j hj
  exact abs_eq_zero.mp (le_antisymm ((hmax' j hj).trans hi0) (abs_nonneg _))

/-- The full geometric cell kernel is exactly a second-order recurrence with both boundaries. -/
private theorem toeplitz_fixed_iff_boundary (q : ℝ) (hq : q ^ 2 = 1 / 2)
    (N : ℕ) (hN : 2 ≤ N) (x : ℕ → ℝ) :
    (∀ i, i < N → dyadicToeplitz q N x i = x i) ↔
      x 1 = q * x 0 ∧
      (∀ k, k + 2 < N → x (k + 2) = 2 * q * x (k + 1) - x k) ∧
      x (N - 2) = q * x (N - 1) := by
  have hq0 : q ≠ 0 := by intro hz; rw [hz] at hq; norm_num at hq
  constructor
  · intro hx
    have hfirst := toeplitz_first q N hN x
    rw [hx 0 (by omega), hx 1 (by omega)] at hfirst
    have hleft : x 1 = q * x 0 := by
      apply (mul_left_cancel₀ hq0)
      nlinarith [hfirst]
    refine ⟨hleft, ?_, ?_⟩
    · intro k hk
      have hmid := toeplitz_middle q N k hk x
      rw [hx k (by omega), hx (k + 1) (by omega), hx (k + 2) hk] at hmid
      apply (mul_left_cancel₀ hq0)
      nlinarith [hmid]
    · have hlast := toeplitz_last q N hN x
      rw [hx (N - 1) (by omega), hx (N - 2) (by omega)] at hlast
      apply (mul_left_cancel₀ hq0)
      nlinarith [hlast]
  · rintro ⟨hfirst, hmiddle, hlast⟩
    let y : ℕ → ℝ := fun i => dyadicToeplitz q N x i - x i
    have hyfirst : y 0 - q * y 1 = 0 := by
      have ht := toeplitz_first q N hN x
      dsimp [y]
      rw [hfirst]
      nlinarith [ht]
    have hymiddle : ∀ k, k + 2 < N →
        (1 + q ^ 2) * y (k + 1) - q * y k - q * y (k + 2) = 0 := by
      intro k hk
      have ht := toeplitz_middle q N k hk x
      dsimp [y]
      rw [hmiddle k hk]
      nlinarith [ht]
    have hylast : y (N - 1) - q * y (N - 2) = 0 := by
      have ht := toeplitz_last q N hN x
      dsimp [y]
      rw [hlast]
      nlinarith [ht]
    have hy := tridiagonal_kernel_zero q hq N hN y hyfirst hymiddle hylast
    intro i hi
    have hh := hy i hi
    dsimp [y] at hh
    linarith


/-- The normalized eight-periodic dyadic cell mode. -/
def mode (q : ℝ) (k : ℕ) : ℝ :=
  match k % 8 with
  | 0 => 1
  | 1 => q
  | 2 => 0
  | 3 => -q
  | 4 => -1
  | 5 => -q
  | 6 => 0
  | _ => q

private theorem mode_step (q : ℝ) (hq : q ^ 2 = 1 / 2) (k : ℕ) :
    mode q (k + 2) = 2 * q * mode q (k + 1) - mode q k := by
  have hk : k % 8 < 8 := Nat.mod_lt k (by omega)
  interval_cases h : k % 8 <;> norm_num [mode, Nat.add_mod, h] <;> nlinarith [hq]

private theorem mode_terminal (q : ℝ) (hq : q ^ 2 = 1 / 2) (k : ℕ) :
    mode q k = q * mode q (k + 1) ↔ (k + 2) % 4 = 1 := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hk : k % 8 < 8 := Nat.mod_lt k (by omega)
  interval_cases h : k % 8 <;>
    have hm : (k + 2) % 4 = ((k % 8 + 2) % 4) := by omega
  all_goals simp only [h] at hm
  all_goals norm_num at hm
  all_goals norm_num [mode, Nat.add_mod, h, hm, hq0]
  all_goals nlinarith [hq]

private theorem recurrence_values (q : ℝ) (hq : q ^ 2 = 1 / 2)
    (N : ℕ) (x : ℕ → ℝ) (hfirst : x 1 = q * x 0)
    (hstep : ∀ k, k + 2 < N → x (k + 2) = 2 * q * x (k + 1) - x k) :
    ∀ k, k < N → x k = x 0 * mode q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases k with _ | k
    · simp [mode]
    rcases k with _ | k
    · simpa [mode, mul_comm] using hfirst
    · have h1 := ih (k + 1) (by omega) (by omega)
      have h0 := ih k (by omega) (by omega)
      rw [hstep k hk, h1, h0, mode_step q hq]
      ring

/-- The complete boundary system has a nonzero mode only in cell counts one modulo four. -/
private theorem boundary_solution_iff (q : ℝ) (hq : q ^ 2 = 1 / 2)
    (N : ℕ) (hN : 2 ≤ N) (x : ℕ → ℝ) :
    (x 1 = q * x 0 ∧
      (∀ k, k + 2 < N → x (k + 2) = 2 * q * x (k + 1) - x k) ∧
      x (N - 2) = q * x (N - 1)) ↔
    (∀ k, k < N → x k = x 0 * mode q k) ∧ (x 0 = 0 ∨ N % 4 = 1) := by
  constructor
  · rintro ⟨hfirst, hstep, hlast⟩
    have hv := recurrence_values q hq N x hfirst hstep
    refine ⟨hv, ?_⟩
    rw [hv (N - 2) (by omega), hv (N - 1) (by omega)] at hlast
    have hz : x 0 * (mode q (N - 2) - q * mode q (N - 1)) = 0 := by
      nlinarith [hlast]
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact Or.inl h0
    · right
      have hidx : N - 2 + 1 = N - 1 := by omega
      have hm := (mode_terminal q hq (N - 2)).mp
        (by simpa only [hidx] using sub_eq_zero.mp h0)
      simpa only [Nat.sub_add_cancel hN] using hm
  · rintro ⟨hv, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hv 1 (by omega)]
      simp [mode, mul_comm]
    · intro k hk
      rw [hv (k + 2) hk, hv (k + 1) (by omega), hv k (by omega), mode_step q hq]
      ring
    · rw [hv (N - 2) (by omega), hv (N - 1) (by omega)]
      rcases hc with hc | hc
      · simp [hc]
      · have hm : mode q (N - 2) = q * mode q (N - 1) := by
          have h := (mode_terminal q hq (N - 2)).mpr (by simpa [Nat.sub_add_cancel hN] using hc)
          simpa only [show N - 2 + 1 = N - 1 by omega] using h
        rw [hm]
        ring


/-- The kernel of the geometric cell matrix minus its identity is completely classified.
Only the first `N` coordinates are constrained; the sequence beyond that window is arbitrary. -/
theorem dyadic_cell_kernel_iff (q : ℝ) (hq : q ^ 2 = 1 / 2)
    (N : ℕ) (x : ℕ → ℝ) :
    (∀ i, i < N → dyadicToeplitz q N x i = x i) ↔
      ∃ a : ℝ, (a = 0 ∨ N % 4 = 1) ∧ ∀ i, i < N → x i = a * mode q i := by
  by_cases hN : 2 ≤ N
  · rw [toeplitz_fixed_iff_boundary q hq N hN x, boundary_solution_iff q hq N hN x]
    constructor
    · rintro ⟨hv, hc⟩
      exact ⟨x 0, hc, hv⟩
    · rintro ⟨a, ha, hv⟩
      have h0 : x 0 = a := by simpa [mode] using hv 0 (by omega)
      simpa only [h0] using And.intro hv ha
  · have hn : N = 0 ∨ N = 1 := by omega
    rcases hn with rfl | rfl
    · constructor
      · intro _
        refine ⟨0, Or.inl rfl, ?_⟩
        intro i hi
        omega
      · intro _ i hi
        omega
    · constructor
      · intro _
        refine ⟨x 0, Or.inr (by norm_num), ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        simp [hi0, mode]
      · intro _ i hi
        have hi0 : i = 0 := by omega
        simp [dyadicToeplitz, hi0]

#print axioms dyadic_cell_kernel_iff

end
end D5.S3.Weil.TestFunctions.DyadicCellKernel
