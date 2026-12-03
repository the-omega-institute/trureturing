/- GID: D5/S3/Arith/ExponentialDiophantine/TiebekabeProblem82
   generality: I
   mirror-B: D5/B/S3/Arith/ExponentialDiophantine/TiebekabeProblem82
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The rational equation in Tiebekabe's Problem 8.2 has exactly one positive solution with odd second exponent. -/

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The signed exponent in Problem 8.2 of arXiv:2609.09214v1 is interpreted in ℚ. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82

private theorem equation_iff_cleared (a y : ℕ) :
    ((5 : ℚ) ^ a = (3 : ℚ) ^ y - (2 : ℚ) ^ ((y : ℤ) - 2)) ↔
      (4 * 5 ^ a + 2 ^ y : ℕ) = 4 * 3 ^ y := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    zpow_natCast_sub_natCast₀ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num only [show (2 : ℚ) ^ (2 : ℕ) = 4 by norm_num]
  constructor
  · intro h
    have cleared : (4 : ℚ) * 5 ^ a + 2 ^ y = 4 * 3 ^ y := by
      linear_combination 4 * h
    exact_mod_cast cleared
  · intro h
    have cleared : (4 : ℚ) * 5 ^ a + 2 ^ y = 4 * 3 ^ y := by
      exact_mod_cast h
    linear_combination cleared / 4

private theorem three_pow_odd_mod_eight {y : ℕ} (hy : Odd y) :
    3 ^ y ≡ 3 [MOD 8] := by
  obtain ⟨k, rfl⟩ := hy
  have square : 3 ^ 2 ≡ 1 [MOD 8] := by decide
  simpa [pow_succ, pow_mul] using (square.pow k).mul (Nat.ModEq.refl 3)

private theorem five_pow_mod_eight (a : ℕ) :
    5 ^ a ≡ 1 [MOD 8] ∨ 5 ^ a ≡ 5 [MOD 8] := by
  have square : 5 ^ 2 ≡ 1 [MOD 8] := by decide
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k ∨ a = 2 * k + 1 :=
    ⟨a / 2, by omega⟩
  rcases hk with rfl | rfl
  · left
    simpa [pow_mul] using square.pow k
  · right
    simpa [pow_succ, pow_mul] using (square.pow k).mul (Nat.ModEq.refl 5)

/-- Problem 8.2 with its positive exponents and the signed exponent of 2. -/
def claim : Prop :=
  ∀ a y : ℕ, 0 < a → 0 < y → Odd y →
    ((5 : ℚ) ^ a = (3 : ℚ) ^ y - (2 : ℚ) ^ ((y : ℤ) - 2) ↔
      a = 2 ∧ y = 3)

/-- The rational equation holds exactly at the stated pair. -/
theorem result : claim := by
  intro a y _ha _hy hyodd
  rw [equation_iff_cleared]
  constructor
  · intro h
    by_cases hyone : y = 1
    · subst y
      norm_num at h
      omega
    have hytwo : 2 ≤ y := by omega
    have splitPower : (2 : ℕ) ^ y = 4 * 2 ^ (y - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hytwo, pow_add]
      rfl
    rw [splitPower] at h
    have sumEq : (5 : ℕ) ^ a + 2 ^ (y - 2) = 3 ^ y := by omega
    by_cases hythree : y = 3
    · subst y
      have hpow : (5 : ℕ) ^ a = 5 ^ 2 := by norm_num at sumEq ⊢; omega
      exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 5) hpow, rfl⟩
    · obtain ⟨k, hk⟩ := hyodd
      have hyfive : 5 ≤ y := by omega
      have twoPower : (2 : ℕ) ^ (y - 2) = 8 * 2 ^ (y - 5) := by
        have hexp : y - 2 = 3 + (y - 5) := by omega
        rw [hexp, pow_add]
        rfl
      have vanishes : 2 ^ (y - 2) ≡ 0 [MOD 8] := by
        rw [twoPower]
        simpa using (show 8 ≡ 0 [MOD 8] by decide).mul_right (2 ^ (y - 5))
      have three : 5 ^ a ≡ 3 [MOD 8] := by
        have residue := (Nat.ModEq.refl (5 ^ a)).add vanishes
        rw [sumEq, Nat.add_zero] at residue
        exact residue.symm.trans (three_pow_odd_mod_eight ⟨k, hk⟩)
      rcases five_pow_mod_eight a with hone | hfive
      · exact False.elim ((by decide : ¬ 1 ≡ 3 [MOD 8]) (hone.symm.trans three))
      · exact False.elim ((by decide : ¬ 5 ≡ 3 [MOD 8]) (hfive.symm.trans three))
  · rintro ⟨rfl, rfl⟩
    decide

end D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
