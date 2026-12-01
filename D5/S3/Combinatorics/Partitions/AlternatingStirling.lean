/- GID: D5/S3/Combinatorics/Partitions/AlternatingStirling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/AlternatingStirling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.Stirling, lit/eagles2022hchromatic]
   utility: none
   digest: Binomially bounded weights preserve the sign of a truncated alternating Stirling sum. -/

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-! Binomially bounded weights preserve the sign of a truncated alternating Stirling sum. -/

set_option Elab.async false

open Finset

namespace D5.S3.Combinatorics.Partitions.AlternatingStirling

private def summand (v s : ℕ) : ℤ :=
  (-1) ^ s * (s.factorial : ℤ) * Nat.stirlingSecond v s

/-- The alternating factorial-weighted Stirling sum, including the cutoff term. -/
def T (v K : ℕ) : ℤ :=
  ∑ s ∈ range (K + 1), (-1 : ℤ) ^ s * (s.factorial : ℤ) * Nat.stirlingSecond v s

/-- The sum with the sign of its cutoff term made positive. -/
def U (v K : ℕ) : ℤ :=
  (-1) ^ K * T v K

private theorem summand_succ_succ (v s : ℕ) :
    summand (v + 1) (s + 1) =
      ((s + 1 : ℕ) : ℤ) * summand v (s + 1) - ((s + 1 : ℕ) : ℤ) * summand v s := by
  simp only [summand, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    pow_succ, Nat.factorial_succ]
  ring

private theorem T_succ_succ (v K : ℕ) :
    T (v + 1) (K + 1) =
      ((K + 1 : ℕ) : ℤ) * summand v (K + 1) - T v K := by
  change (∑ s ∈ range (K + 1 + 1), summand (v + 1) s) =
    ((K + 1 : ℕ) : ℤ) * summand v (K + 1) - ∑ s ∈ range (K + 1), summand v s
  rw [sum_range_succ']
  have hzero : summand (v + 1) 0 = 0 := by simp [summand]
  rw [hzero, add_zero]
  calc
    _ = (∑ s ∈ range (K + 1),
        (((s + 1 : ℕ) : ℤ) * summand v (s + 1) - (s : ℤ) * summand v s)) -
        ∑ s ∈ range (K + 1), summand v s := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun s _ => ?_
          rw [summand_succ_succ, Nat.cast_add, Nat.cast_one]
          ring
    _ = _ := by
      rw [sum_range_sub (fun s : ℕ => (s : ℤ) * summand v s)]
      simp

/-- The recurrence at positive row and cutoff indices, including their diagonal. -/
theorem U_succ_succ (v K : ℕ) :
    U (v + 1) (K + 1) =
      ((K + 1 : ℕ) : ℤ) * ((K + 1).factorial : ℤ) * Nat.stirlingSecond v (K + 1) + U v K := by
  rw [U, T_succ_succ, U, summand]
  have hsign : (-1 : ℤ) ^ (K + 1) * (-1) ^ (K + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hneg : (-1 : ℤ) ^ (K + 1) = -((-1 : ℤ) ^ K) := by simp [pow_succ]
  calc
    _ = ((-1 : ℤ) ^ (K + 1) * (-1) ^ (K + 1)) *
        (((K + 1 : ℕ) : ℤ) * ((K + 1).factorial : ℤ) * Nat.stirlingSecond v (K + 1)) -
        (-1 : ℤ) ^ (K + 1) * T v K := by ring
    _ = _ := by rw [hsign, hneg]; ring

private theorem T_diag (v : ℕ) : T v v = (-1) ^ v := by
  induction v with
  | zero => simp [T]
  | succ v ih =>
    rw [T_succ_succ, ih]
    simp [summand, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self v), pow_succ]

/-- Once the cutoff reaches the row index, the alternating sum is the sign of the row. -/
theorem T_of_le {v K : ℕ} (h : v ≤ K) : T v K = (-1) ^ v := by
  induction K with
  | zero => simpa [Nat.eq_zero_of_le_zero h] using T_diag 0
  | succ K ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · subst v
      exact T_diag _
    · rw [T, sum_range_succ]
      change T v K + summand v (K + 1) = _
      rw [ih (Nat.le_of_lt_succ hlt)]
      simp [summand, Nat.stirlingSecond_eq_zero_of_lt hlt]

theorem U_zero_succ (v : ℕ) : U (v + 1) 0 = 0 := by
  simp [U, T]

theorem U_one_succ (v : ℕ) : U (v + 1) 1 = 1 := by
  simp [U, T, sum_range_succ, Nat.stirlingSecond_one_right]

/-- Below the row index the signed cutoff sum is nonnegative. -/
theorem U_nonneg_of_lt {v K : ℕ} (h : K < v) : 0 ≤ U v K := by
  induction K generalizing v with
  | zero =>
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [U_zero_succ]
  | succ K ih =>
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    rw [U_succ_succ]
    exact add_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)) (ih (by omega))

/-- In a Stirling column, every step past the diagonal grows at least by the column index. -/
theorem pow_le_stirlingSecond (K : ℕ) (hK : 0 < K) (d : ℕ) :
    K ^ d ≤ Nat.stirlingSecond (K + d) K := by
  induction d with
  | zero => simp [Nat.stirlingSecond_self]
  | succ d ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.stirlingSecond_succ_left (K + d) K (Nat.ne_of_gt hK)]
    exact (Nat.mul_le_mul_left K ih).trans (Nat.le_add_right _ _)

/-- The factorial and the Stirling column supply this lower bound for the cutoff sum. -/
theorem factorial_mul_pow_le_U {v K : ℕ} (hK : 0 < K) (h : K < v) :
    (K.factorial : ℤ) * (K : ℤ) ^ (v - K) ≤ U v K := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  have hle : K + 1 ≤ v := by omega
  have hexp : v + 1 - (K + 1) = v - (K + 1) + 1 := by omega
  have hStirling := pow_le_stirlingSecond (K + 1) (by omega) (v - (K + 1))
  rw [Nat.add_sub_of_le hle] at hStirling
  have hcast : ((K + 1 : ℕ) : ℤ) ^ (v - (K + 1)) ≤
      (Nat.stirlingSecond v (K + 1) : ℤ) := by exact_mod_cast hStirling
  rw [U_succ_succ, hexp, pow_succ']
  calc
    _ = (((K + 1 : ℕ) : ℤ) * ((K + 1).factorial : ℤ)) *
        ((K + 1 : ℕ) : ℤ) ^ (v - (K + 1)) := by ring
    _ ≤ (((K + 1 : ℕ) : ℤ) * ((K + 1).factorial : ℤ)) *
        (Nat.stirlingSecond v (K + 1) : ℤ) :=
      mul_le_mul_of_nonneg_left hcast (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (U_nonneg_of_lt (by omega))

private theorem two_pow_le_factorial (K : ℕ) : 2 ^ K ≤ (K + 1).factorial := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [pow_succ, Nat.factorial_succ]
    exact Nat.mul_le_mul ih (by omega) |>.trans_eq (Nat.mul_comm _ _)

/-- For cutoff at least two, the signed sum dominates half the subsets of the row. -/
theorem two_pow_le_U {v K : ℕ} (hK : 2 ≤ K) (h : K < v) :
    (2 : ℤ) ^ (v - 1) ≤ U v K := by
  have hfac : 2 ^ (K - 1) ≤ K.factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ K by omega)] using two_pow_le_factorial (K - 1)
  have hpow : 2 ^ (v - K) ≤ K ^ (v - K) :=
    Nat.pow_le_pow_left hK _
  have hnat : 2 ^ (v - 1) ≤ K.factorial * K ^ (v - K) := by
    rw [show v - 1 = (K - 1) + (v - K) by omega, pow_add]
    exact Nat.mul_le_mul hfac hpow
  exact (show (2 : ℤ) ^ (v - 1) ≤ (K.factorial : ℤ) * (K : ℤ) ^ (v - K) by
    exact_mod_cast hnat).trans (factorial_mul_pow_le_U (by omega) h)


private theorem neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with h | h <;> simp [pow_succ, h]

private theorem sign_eq_one_or_neg_one (K v : ℕ) :
    (-1 : ℤ) ^ K * (-1) ^ v = 1 ∨ (-1 : ℤ) ^ K * (-1) ^ v = -1 := by
  rw [← pow_add]
  exact neg_one_pow_eq_one_or_neg_one _

private def penalty (R K v : ℕ) : ℤ :=
  if (-1 : ℤ) ^ K * (-1) ^ v = -1 then R.choose v else 0

private theorem penalty_nonneg (R K v : ℕ) : 0 ≤ penalty R K v := by
  unfold penalty
  split <;> positivity

private theorem two_mul_penalty (R K v : ℕ) :
    2 * penalty R K v = (R.choose v : ℤ) - (-1) ^ K * ((-1) ^ v * R.choose v) := by
  rcases sign_eq_one_or_neg_one K v with h | h
  · have hne : (-1 : ℤ) ^ K * (-1) ^ v ≠ -1 := by rw [h]; decide
    rw [penalty, ite_eq_right hne, ← mul_assoc, h]
    ring
  · rw [penalty, ite_eq_left h, ← mul_assoc, h]
    ring

private theorem sum_penalty (R K : ℕ) (hR : 0 < R) :
    (∑ v ∈ range (R + 1), penalty R K v) = (2 : ℤ) ^ (R - 1) := by
  have htotal : (∑ v ∈ range (R + 1), (R.choose v : ℤ)) = (2 : ℤ) ^ R := by
    exact_mod_cast Nat.sum_range_choose R
  have halt := Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hR)
  have hdouble : 2 * (∑ v ∈ range (R + 1), penalty R K v) = (2 : ℤ) ^ R := by
    simp_rw [mul_sum, two_mul_penalty, sum_sub_distrib, htotal, ← mul_sum, halt, mul_zero, sub_zero]
  have hpow : (2 : ℤ) ^ R = 2 * 2 ^ (R - 1) := by
    calc
      _ = (2 : ℤ) ^ (R - 1 + 1) := by rw [Nat.sub_add_cancel hR]
      _ = _ := pow_succ' _ _
  omega

section OrderedRing

variable {A : Type*} [Ring A]

/-- The signed weighted sum at cutoff zero is its term at index zero. -/
theorem weightedU_zero (R : ℕ) (a : ℕ → A) :
    (∑ v ∈ range (R + 1), a v * (U v 0 : A)) = a 0 := by
  rw [sum_range_succ']
  have hzero : U 0 0 = 1 := by simp [U, T]
  simp [U_zero_succ, hzero]

/-- At cutoff one, every positive index has weight one and index zero has weight minus one. -/
theorem weightedU_one (R : ℕ) (a : ℕ → A) :
    (∑ v ∈ range (R + 1), a v * (U v 1 : A)) =
      (∑ v ∈ range R, a (v + 1)) - a 0 := by
  rw [sum_range_succ']
  have hzero : U 0 1 = -1 := by simp [U, T, sum_range_succ]
  simp [U_one_succ, hzero, sub_eq_add_neg]

variable [LinearOrder A] [IsStrictOrderedRing A]

private theorem neg_penalty_le_weightedU (R K v : ℕ) (a : A) (ha : 0 ≤ a)
    (hub : a ≤ (R.choose v : A)) : -((penalty R K v : ℤ) : A) ≤ a * (U v K : A) := by
  by_cases hv : v ≤ K
  · rcases sign_eq_one_or_neg_one K v with h | h
    · have hne : (-1 : ℤ) ^ K * (-1) ^ v ≠ -1 := by rw [h]; decide
      simpa [U, T_of_le hv, h, penalty, hne] using ha
    · simpa [U, T_of_le hv, h, penalty] using neg_le_neg hub
  · have hp : (0 : A) ≤ (penalty R K v : A) := Int.cast_nonneg (penalty_nonneg R K v)
    exact (neg_nonpos.mpr hp).trans
      (mul_nonneg ha (Int.cast_nonneg (U_nonneg_of_lt (Nat.lt_of_not_ge hv))))

/-- The cutoff at least two case of the bounded alternating Stirling sum. -/
theorem weightedU_nonneg_of_two_le {R K : ℕ} (hK : 2 ≤ K) (hKR : K < R)
    (a : ℕ → A) (ha : ∀ v ≤ R, 0 ≤ a v) (hub : ∀ v ≤ R, a v ≤ (R.choose v : A))
    (htop : a R = 1) :
    0 ≤ ∑ v ∈ range (R + 1), a v * (U v K : A) := by
  have hrest : -(∑ v ∈ range R, (penalty R K v : A)) ≤
      ∑ v ∈ range R, a v * (U v K : A) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun v hv =>
      neg_penalty_le_weightedU R K v (a v) (ha v (Nat.le_of_lt (mem_range.mp hv)))
        (hub v (Nat.le_of_lt (mem_range.mp hv)))
  have hbudget : (∑ v ∈ range R, penalty R K v) ≤ (2 : ℤ) ^ (R - 1) := by
    rw [← sum_penalty R K (by omega), sum_range_succ]
    exact le_add_of_nonneg_right (penalty_nonneg R K R)
  have hpay : (∑ v ∈ range R, (penalty R K v : A)) ≤ (U R K : A) := by
    exact_mod_cast hbudget.trans (two_pow_le_U hK hKR)
  rw [sum_range_succ, htop, one_mul]
  exact neg_le_iff_add_nonneg.mp ((neg_le_neg hpay).trans hrest)

/-- Equation (11) with the cutoff sign absorbed into the Stirling summand. -/
theorem weightedU_nonneg {R K : ℕ} (hKR : K < R)
    (a : ℕ → A) (ha : ∀ v ≤ R, 0 ≤ a v) (hub : ∀ v ≤ R, a v ≤ (R.choose v : A))
    (htop : a R = 1) :
    0 ≤ ∑ v ∈ range (R + 1), a v * (U v K : A) := by
  rcases K with _ | _ | K
  · rw [weightedU_zero]
    exact ha 0 (Nat.zero_le R)
  · rw [weightedU_one]
    have hzero : a 0 ≤ 1 := by simpa using hub 0 (Nat.zero_le R)
    obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
    rw [sum_range_succ, htop]
    exact sub_nonneg.mpr (hzero.trans (le_add_of_nonneg_left (sum_nonneg fun v hv =>
      ha (v + 1) (by have := mem_range.mp hv; omega))))
  · exact weightedU_nonneg_of_two_le (by omega) hKR a ha hub htop

end OrderedRing

/-- Equation (11) in its original form over a linearly ordered commutative ring. -/
theorem bounded_alternating_stirling_sum
    {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
    {R K : ℕ} (hKR : K < R)
    (a : ℕ → A) (ha : ∀ v ≤ R, 0 ≤ a v) (hub : ∀ v ≤ R, a v ≤ (R.choose v : A))
    (htop : a R = 1) :
    0 ≤ (-1 : A) ^ K * ∑ v ∈ range (R + 1), a v * (T v K : A) := by
  rw [mul_sum]
  simpa only [U, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_left_comm] using
    weightedU_nonneg hKR a ha hub htop

end D5.S3.Combinatorics.Partitions.AlternatingStirling
