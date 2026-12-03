/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideArithmetic
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiWideArithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.NormNum]
   utility: none
   digest: Order inequalities for wide grids of length at least sixteen. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiStrongPathBridge
import Mathlib.Tactic.NormNum

namespace GaoLiStrongPath

/-- The integer mass bounds for ordered widths at least three. -/
theorem wide_mass_bounds {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) :
    0 < mass i j ∧ (mass i j).natAbs < 7 * j ^ 2 := by
  have hi' : (3 : ℤ) ≤ i := by exact_mod_cast hi
  have hj' : (3 : ℤ) ≤ j := by exact_mod_cast hi.trans hij
  have hij' : (i : ℤ) ≤ j := by exact_mod_cast hij
  have hf := mass_eq (show 1 ≤ i by omega) (show 1 ≤ j by omega)
  have hp : 0 < mass i j := by
    nlinarith only [hf, hi', hj', mul_nonneg (show 0 ≤ (i : ℤ) - 3 by omega)
      (show 0 ≤ (j : ℤ) - 3 by omega)]
  refine ⟨hp, ?_⟩
  rw [← Int.ofNat_lt, Int.natAbs_of_nonneg hp.le]
  push_cast
  nlinarith only [hf, hi', hj', hij', mul_nonneg (show 0 ≤ (j : ℤ) - i by omega)
    (show 0 ≤ (j : ℤ) by omega)]

private theorem length_growth {j : ℕ} (hj : 16 ≤ j) :
    (7 * j ^ 2) ^ 4 < 8 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hscale : 16 * (j + 1) ≤ 17 * j := by omega
    have hp := Nat.pow_le_pow_left hscale 8
    simp only [mul_pow] at hp
    have hconstants : 17 ^ 8 < 16 ^ 8 * 8 := by decide
    have hstep : (j + 1) ^ 8 < 8 * j ^ 8 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 16 ^ 8)
      calc
        _ ≤ 17 ^ 8 * j ^ 8 := hp
        _ < (16 ^ 8 * 8) * j ^ 8 :=
          Nat.mul_lt_mul_of_pos_right hconstants (by positivity)
        _ = _ := by ring
    have hr : (7 * (j + 1) ^ 2) ^ 4 < 8 * (7 * j ^ 2) ^ 4 := by
      simp only [mul_pow, ← pow_mul]
      calc
        7 ^ 4 * (j + 1) ^ (2 * 4) < 7 ^ 4 * (8 * j ^ 8) :=
          Nat.mul_lt_mul_of_pos_left hstep (by decide)
        _ = _ := by ac_rfl
    rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ (8 : ℕ), mul_comm (8 ^ (j - 1)) 8]
    exact hr.trans (Nat.mul_lt_mul_of_pos_left ih (by decide))

private theorem width_growth {i : ℕ} (hi : 5 ≤ i) : i ≤ 2 ^ (i - 2) := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ]
    omega

/-- For lengths at least sixteen the lower order bound strictly exceeds the upper one. -/
theorem wide_order_comparison {i j M : ℕ} (hi : 3 ≤ i)
    (hj : 16 ≤ j) (hM : M < 7 * j ^ 2) :
    M ^ (i - 1) * (if i % 3 = 2 then (6 * i) ^ (j - 1) else 1) <
      (6 * 4 ^ (i - 2)) ^ (j - 1) := by
  have hgrowth := length_growth hj
  split_ifs with hs
  · have hi5 : 5 ≤ i := by omega
    have hsmall : (M ^ (i - 1)) ^ 4 < (8 ^ (i - 1)) ^ (j - 1) := by
      have h₁ : M ^ 4 < 8 ^ (j - 1) :=
        (Nat.pow_lt_pow_left hM (by decide)).trans hgrowth
      have h₂ := Nat.pow_lt_pow_left h₁ (show i - 1 ≠ 0 by omega)
      simpa only [← pow_mul, Nat.mul_comm 4 (i - 1), Nat.mul_comm (j - 1) (i - 1)] using h₂
    have hbase : (6 * i) ^ 4 * 8 ^ (i - 1) ≤ (6 * 4 ^ (i - 2)) ^ 4 := by
      have h₁ := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 6 (width_growth hi5)) 4
      have h₂ : 8 ^ (i - 1) ≤ 2 ^ ((i - 2) * 4) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc
        _ ≤ (6 * 2 ^ (i - 2)) ^ 4 * 2 ^ ((i - 2) * 4) := Nat.mul_le_mul h₁ h₂
        _ = _ := by
          rw [pow_mul (2 : ℕ) (i - 2) 4, ← mul_pow, mul_assoc, ← mul_pow]
          rfl
    apply lt_of_not_ge
    intro hcontra
    have hcontra4 := Nat.pow_le_pow_left hcontra 4
    have hpos : 0 < ((6 * i) ^ (j - 1)) ^ 4 := by positivity
    have hfinal : (M ^ (i - 1) * (6 * i) ^ (j - 1)) ^ 4 <
        ((6 * 4 ^ (i - 2)) ^ (j - 1)) ^ 4 := by
      calc
        _ = (M ^ (i - 1)) ^ 4 * ((6 * i) ^ (j - 1)) ^ 4 := mul_pow _ _ _
        _ < (8 ^ (i - 1)) ^ (j - 1) * ((6 * i) ^ (j - 1)) ^ 4 :=
          Nat.mul_lt_mul_of_pos_right hsmall hpos
        _ = ((6 * i) ^ 4 * 8 ^ (i - 1)) ^ (j - 1) := by
          rw [mul_pow ((6 * i) ^ 4) (8 ^ (i - 1)), mul_comm ((8 ^ (i - 1)) ^ (j - 1)), ← pow_mul (6 * i),
            ← pow_mul (6 * i), Nat.mul_comm (j - 1) 4]
        _ ≤ ((6 * 4 ^ (i - 2)) ^ 4) ^ (j - 1) := Nat.pow_le_pow_left hbase _
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 (j - 1)]
    exact (not_lt_of_ge hcontra4) hfinal
  · have h4 : M < 4 ^ (j - 1) := by
      apply lt_of_not_ge
      intro hc
      have hc' := Nat.pow_le_pow_left hc 4
      have h₁ : (4 ^ (j - 1)) ^ 4 ≥ 8 ^ (j - 1) := by
        rw [← pow_mul, Nat.mul_comm (j - 1) 4, pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      have h₂ : M ^ 4 < 8 ^ (j - 1) :=
        (Nat.pow_lt_pow_left hM (by decide)).trans hgrowth
      exact (not_lt_of_ge (h₁.trans hc')) h₂
    have h₁ : 4 ^ (i - 1) ≤ 6 * 4 ^ (i - 2) := by
      rw [show i - 1 = (i - 2) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (by decide)
    rw [mul_one]
    have h₂ := Nat.pow_lt_pow_left h4 (show i - 1 ≠ 0 by omega)
    rw [← pow_mul, Nat.mul_comm (j - 1) (i - 1), pow_mul] at h₂
    exact h₂.trans_le (Nat.pow_le_pow_left h₁ _)

end GaoLiStrongPath
