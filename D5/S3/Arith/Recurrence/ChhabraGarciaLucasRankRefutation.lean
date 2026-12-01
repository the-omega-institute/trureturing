/- GID: D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Int.ModEq, mathlib/module/Mathlib.NumberTheory.Padics.PadicVal.Basic, mathlib/module/Mathlib.Tactic.IntervalCases, mathlib/module/Mathlib.Tactic.Ring]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.claim; result=D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.result; claim=D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.claim
   digest: A Lucas sequence with rank five at the prime five has rank exponent one. -/

import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! The fifth Lucas term gives a counterexample to Problem 8.5 of Chhabra and Garcia. -/

namespace D5.S3.Arith.Recurrence.ChhabraGarciaLucasRankRefutation

/-- The fundamental Lucas sequence of Chhabra and Garcia, with arbitrary integer coefficients. -/
def U (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * U P Q (n + 1) - Q * U P Q n

/-- The first index at least two at which the term is divisible by the modulus. -/
def HasRank (P Q : ℤ) (p n : ℕ) : Prop :=
  IsLeast {j : ℕ | 2 ≤ j ∧ (p : ℤ) ∣ U P Q j} n

/-- Problem 8.5, with the nonzero guard for the paper's infinite valuation at zero. -/
def claim : Prop :=
  ∀ p n k : ℕ, p.Prime → 1 ≤ n → 1 ≤ k →
    ∃ P Q : ℤ, HasRank P Q p n ∧ U P Q n ≠ 0 ∧ padicValInt p (U P Q n) = k

private theorem fifth_identity (P Q : ℤ) :
    U P Q 5 = (P ^ 2 + Q) ^ 2 - 5 * P ^ 2 * (P ^ 2 + Q) + 5 * P ^ 4 := by
  simp only [U]
  ring

private theorem rank_five_mod_twenty_five {P Q : ℤ} (h : HasRank P Q 5 5) :
    U P Q 5 % 25 = 5 := by
  have hP : ¬ (5 : ℤ) ∣ P := by
    intro hp
    have hu : U P Q 2 = P := by simp [U]
    have hle : 5 ≤ 2 := h.2 ⟨le_rfl, hu.symm ▸ hp⟩
    omega
  have h5 : (5 : ℤ) ∣ U P Q 5 := h.1.2
  have hSquare : (5 : ℤ) ∣ (P ^ 2 + Q) ^ 2 := by
    have heq : (P ^ 2 + Q) ^ 2 = U P Q 5 + 5 * (P ^ 2 * (P ^ 2 + Q) - P ^ 4) := by
      rw [fifth_identity]
      ring
    rw [heq]
    exact dvd_add h5 (dvd_mul_right _ _)
  have hSum : (5 : ℤ) ∣ P ^ 2 + Q :=
    (show Prime (5 : ℤ) by
      norm_num
      decide).dvd_of_dvd_pow hSquare
  have hPower : P ^ 4 % 5 = 1 := by
    have hNonzero : P % 5 ≠ 0 := by
      simpa only [Int.dvd_iff_emod_eq_zero] using hP
    have hLower : 0 ≤ P % 5 := Int.emod_nonneg _ (by decide)
    have hUpper : P % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    have hCongruent := ((Int.mod_modEq P 5).pow 4).eq
    rw [← hCongruent]
    interval_cases P % 5 <;> norm_num at *
  obtain ⟨m, hm⟩ := hSum
  have heq : U P Q 5 = 25 * (m ^ 2 - P ^ 2 * m) + 5 * P ^ 4 := by
    rw [fifth_identity, hm]
    ring
  omega

/-- The attainable rank five at the prime five precludes rank exponent two. -/
theorem result : ¬ claim := by
  intro hall
  obtain ⟨P, Q, hRank, _, hVal⟩ :=
    hall 5 5 2 (by decide) (by decide) (by decide)
  have h25 : (25 : ℤ) ∣ U P Q 5 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    simpa [hVal] using (padicValInt_dvd (p := 5) (U P Q 5))
  have hResidue := rank_five_mod_twenty_five hRank
  omega

end D5.S3.Arith.Recurrence.ChhabraGarciaLucasRankRefutation
