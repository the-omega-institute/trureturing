import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace DyadicSquareBlockDraft

/-- A fixed dyadic valuation is assigned throughout each whole square block. -/
def parameterIndex (j : ℕ) : ℕ := (Nat.sqrt j + 1).factorization 2

/-- Each sufficiently late proportional window on the logarithmic lattice
contains an arbitrarily long complete block for any one fixed parameter. -/
theorem eventually_contains_square_block (k N : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ m : ℕ, J ≤ m ^ 2 ∧
      (((m + 1) ^ 2 : ℕ) : ℝ) ≤ b * (J : ℝ) ∧ N ≤ 2 * m + 1 ∧
      ∀ j : ℕ, m ^ 2 ≤ j → j < (m + 1) ^ 2 → parameterIndex j = k := by
  let p : ℕ := 2 ^ k
  have hp : 0 < p := by positivity
  let C : ℕ := 3 * p + 1
  let δ : ℝ := Real.sqrt b - 1
  have hsqrt : 1 < Real.sqrt b := Real.lt_sqrt_of_sq_lt (by simpa using hb)
  have hδ : 0 < δ := sub_pos.mpr hsqrt
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) / δ)
  let Q := max K N
  refine ⟨Q ^ 2, ?_⟩
  intro J hJ
  let t := Nat.sqrt J
  have hQ : Q ≤ t := Nat.le_sqrt.mpr (by simpa only [pow_two] using hJ)
  let a := (t + 1) / (2 * p)
  let r := 2 * a + 3
  let m := p * r - 1
  have hr : 0 < r := by dsimp [r]; omega
  have hmSucc : m + 1 = p * r := Nat.sub_add_cancel (Nat.succ_le_of_lt (mul_pos hp hr))
  have hrExpr : p * r = 2 * p * a + 3 * p := by dsimp only [r]; ring
  have hquot : 2 * p * a ≤ t + 1 := by
    simpa only [a, Nat.mul_comm (2 * p)] using Nat.div_mul_le_self (t + 1) (2 * p)
  have hquotHi : t + 1 < 2 * p * a + 2 * p := by
    have hrest := Nat.mod_lt (t + 1) (by positivity : 0 < 2 * p)
    have he := Nat.mod_add_div (t + 1) (2 * p)
    change (t + 1) % (2 * p) + 2 * p * a = t + 1 at he
    omega
  have htm : t + 1 ≤ m := by
    apply Nat.lt_succ_iff.mp
    change t + 1 < m + 1
    rw [hmSucc, hrExpr]
    omega
  have hmC : m + 1 ≤ t + C := by rw [hmSucc, hrExpr]; dsimp only [C]; omega
  have hJm : J ≤ m ^ 2 :=
    (Nat.lt_succ_sqrt' J).le.trans (Nat.pow_le_pow_left htm 2)
  have hNt : N ≤ t := (le_max_right K N).trans hQ
  have hKm : K ≤ t := (le_max_left K N).trans hQ
  have hC : (C : ℝ) ≤ δ * (t : ℝ) := by
    have htK : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast hKm
    have hcore : (C : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    rw [mul_comm]
    exact hcore.le.trans (mul_le_mul_of_nonneg_right htK hδ.le)
  have hbound : ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt b * (t : ℝ) := by
    have h := (show ((m + 1 : ℕ) : ℝ) ≤ (t : ℝ) + (C : ℝ) by exact_mod_cast hmC)
    dsimp [δ] at hC
    linarith only [h, hC]
  have hsq : (((m + 1) ^ 2 : ℕ) : ℝ) ≤ b * (J : ℝ) := by
    push_cast
    calc
      _ ≤ (Real.sqrt b * (t : ℝ)) ^ 2 := by
        exact (sq_le_sq₀ (by positivity) (by positivity)).2 (by simpa using hbound)
      _ = b * (t : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ b)]
      _ ≤ b * (J : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ b)
        exact_mod_cast Nat.sqrt_le' J
  refine ⟨m, hJm, hsq, by omega, ?_⟩
  intro j hj hj'
  have hlow : m ≤ Nat.sqrt j := Nat.le_sqrt.mpr (by simpa only [pow_two] using hj)
  have hhigh : Nat.sqrt j < m + 1 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using hj')
  have hroot : Nat.sqrt j = m := by omega
  have hnodvd : ¬ 2 ∣ r := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp only [r]
    omega
  have hrFac : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnodvd
  rw [parameterIndex, hroot, hmSucc, Nat.factorization_mul hp.ne' hr.ne',
    Finsupp.add_apply, hrFac, add_zero]
  simp [p, Nat.prime_two.factorization_pow]

end DyadicSquareBlockDraft
