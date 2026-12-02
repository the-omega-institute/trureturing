/- GID: D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36
   generality: I
   mirror-B: D5/B/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36
   mirror-E: none(waiver:designated-refutation-result)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.claim; result=D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.result; claim=D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.claim
   digest: Exactly the necklace rows of indices one and three are infinitely log-concave. -/

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitely log-concave necklace rows

Amdeberhan–Can–Moll, arXiv:1106.4693v1, Eq. (3.2) and Problem 3.6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NecklaceRows.AmdeberhanCanMollProblem36

open Polynomial

/-- Equation (3.2), with rational coefficients. -/
noncomputable def necklace (t : ℕ) : ℚ[X] :=
  C (1 / 2 : ℚ) * (1 + X) ^ t +
    C (1 / 2 : ℚ) * (1 + X ^ 2) ^ (t / 2) * (1 + X) ^ (t % 2)

/-- The coefficient sequence on integer indices. Polynomial coefficients beyond the
upper endpoint vanish, and negative indices are explicitly set to zero. -/
noncomputable def row (t : ℕ) (i : ℤ) : ℚ :=
  if 0 ≤ i then (necklace t).coeff i.toNat else 0

/-- The operator in Problem 3.6, evaluated by the same formula on any rational row. -/
def L (a : ℤ → ℚ) (i : ℤ) : ℚ :=
  a i ^ 2 - a (i - 1) * a (i + 1)

/-- All iterations, including the original row at iteration zero. -/
def InfinitelyLogConcave (a : ℤ → ℚ) : Prop :=
  ∀ (j : ℕ) (i : ℤ), 0 ≤ (L^[j] a) i

/-- The all-positive-index assertion of Problem 3.6. -/
def claim : Prop :=
  ∀ (t j : ℕ) (i : ℤ), 0 < t → 0 ≤ i → i ≤ (t : ℤ) →
    0 ≤ (L^[j] (row t)) i

private theorem necklace_even (m : ℕ) :
    necklace (2 * m) =
      C (1 / 2 : ℚ) * (1 + X) ^ (2 * m) + C (1 / 2 : ℚ) * (1 + X ^ 2) ^ m := by
  have hDiv : (2 * m) / 2 = m := by omega
  have hMod : (2 * m) % 2 = 0 := by omega
  simp [necklace, hDiv, hMod]

private theorem necklace_odd (m : ℕ) :
    necklace (2 * m + 1) = (1 + X) * necklace (2 * m) := by
  have hDiv : (2 * m + 1) / 2 = m := by omega
  have hMod : (2 * m + 1) % 2 = 1 := by omega
  rw [necklace, hDiv, hMod, necklace_even, pow_succ, pow_one]
  ring

private theorem coeff_even (m k : ℕ) :
    (necklace (2 * m)).coeff k =
      (1 / 2 : ℚ) * ((2 * m).choose k : ℚ) +
        (1 / 2 : ℚ) * (if 2 ∣ k then (m.choose (k / 2) : ℚ) else 0) := by
  have hExpand : (1 + X ^ 2 : ℚ[X]) ^ m = expand ℚ 2 ((1 + X) ^ m) := by
    simp [map_pow, map_add, expand_X]
  rw [necklace_even, coeff_add, coeff_C_mul, coeff_C_mul, hExpand,
    coeff_expand (by decide : 0 < (2 : ℕ))]
  simp only [coeff_one_add_X_pow]

private theorem coeff_odd_zero (m : ℕ) :
    (necklace (2 * m + 1)).coeff 0 = (necklace (2 * m)).coeff 0 := by
  rw [necklace_odd, add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero]

private theorem coeff_odd_succ (m k : ℕ) :
    (necklace (2 * m + 1)).coeff (k + 1) =
      (necklace (2 * m)).coeff (k + 1) + (necklace (2 * m)).coeff k := by
  rw [necklace_odd, add_mul, one_mul, coeff_add, coeff_X_mul]

private theorem choose_two (n : ℕ) (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  have h := congrArg (fun d : ℕ => (d : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose n 2)
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_sub hn,
    Nat.factorial_succ] at h
  linear_combination -h

private theorem choose_three (n : ℕ) (hn : 2 ≤ n) :
    6 * (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
  have hn' : 1 ≤ n := by omega
  have h := congrArg (fun d : ℕ => (d : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_sub hn,
    Nat.cast_sub hn', Nat.factorial_succ] at h
  linear_combination -h

private theorem even_zero (m : ℕ) : (necklace (2 * m)).coeff 0 = 1 := by
  norm_num [coeff_even]

private theorem even_one (m : ℕ) : (necklace (2 * m)).coeff 1 = (m : ℚ) := by
  norm_num [coeff_even, Nat.choose_one_right]
  ring

private theorem even_two (m : ℕ) (hm : 1 ≤ m) :
    (necklace (2 * m)).coeff 2 = (m : ℚ)^2 := by
  have h := choose_two (2 * m) (by omega)
  push_cast at h
  norm_num [coeff_even, Nat.choose_one_right]
  linear_combination h / 4

private theorem even_three (m : ℕ) (hm : 1 ≤ m) :
    3 * (necklace (2 * m)).coeff 3 = (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) := by
  have h := choose_three (2 * m) (by omega)
  push_cast at h
  norm_num [coeff_even]
  linear_combination h / 4

private theorem odd_zero (m : ℕ) : (necklace (2 * m + 1)).coeff 0 = 1 := by
  rw [coeff_odd_zero, even_zero]

private theorem odd_one (m : ℕ) : (necklace (2 * m + 1)).coeff 1 = (m : ℚ) + 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_odd_succ, even_one, even_zero]

private theorem odd_two (m : ℕ) (hm : 1 ≤ m) :
    (necklace (2 * m + 1)).coeff 2 = (m : ℚ) * ((m : ℚ) + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_odd_succ, even_two m hm, even_one]
  ring

private theorem odd_three (m : ℕ) (hm : 1 ≤ m) :
    3 * (necklace (2 * m + 1)).coeff 3 = (m : ℚ) * (2 * (m : ℚ)^2 + 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, coeff_odd_succ, even_two m hm]
  change 3 * ((necklace (2 * m)).coeff 3 + (m : ℚ)^2) = _
  linear_combination even_three m hm

private theorem row_nat (t k : ℕ) : row t (k : ℤ) = (necklace t).coeff k := by
  simp [row]

private theorem row_neg (t : ℕ) {i : ℤ} (hi : i < 0) : row t i = 0 := by
  simp [row, not_le.mpr hi]

private theorem necklace_natDegree_le (t : ℕ) : (necklace t).natDegree ≤ t := by
  unfold necklace
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · have hLeft : (C (1 / 2 : ℚ) * (1 + X ^ 2) ^ (t / 2)).natDegree ≤
        t / 2 * 2 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    have hRight : ((1 + X : ℚ[X]) ^ (t % 2)).natDegree ≤ t % 2 := by simp
    exact natDegree_mul_le.trans ((Nat.add_le_add hLeft hRight).trans (by omega))

private theorem row_outside (t : ℕ) {i : ℤ} (hi : i < 0 ∨ (t : ℤ) < i) :
    row t i = 0 := by
  rcases hi with hi | hi
  · exact row_neg t hi
  have hNonneg : 0 ≤ i := by omega
  rw [row, ite_eq_left hNonneg]
  apply coeff_eq_zero_of_natDegree_lt ((necklace_natDegree_le t).trans_lt ?_)
  omega

private theorem L_outside {a : ℤ → ℚ} {t : ℕ}
    (h : ∀ i : ℤ, i < 0 ∨ (t : ℤ) < i → a i = 0)
    {i : ℤ} (hi : i < 0 ∨ (t : ℤ) < i) : L a i = 0 := by
  rw [L, h i hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rcases hi with hi | hi
  · rw [h (i - 1) (Or.inl (by omega)), zero_mul, sub_zero]
  · rw [h (i + 1) (Or.inr (by omega)), mul_zero, sub_zero]

private theorem iterate_outside (t j : ℕ) {i : ℤ} (hi : i < 0 ∨ (t : ℤ) < i) :
    (L^[j] (row t)) i = 0 := by
  induction j generalizing i with
  | zero => exact row_outside t hi
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact L_outside (fun _ ho => ih ho) hi

/-- Checking the infinite zero extension gives exactly the test on indices `0,…,t`. -/
private theorem infinitelyLogConcave_iff_bounded (t : ℕ) :
    InfinitelyLogConcave (row t) ↔
      ∀ (j : ℕ) (i : ℤ), 0 ≤ i → i ≤ (t : ℤ) → 0 ≤ (L^[j] (row t)) i := by
  constructor
  · intro h j i _ _
    exact h j i
  · intro h j i
    by_cases hi : i < 0 ∨ (t : ℤ) < i
    · rw [iterate_outside t j hi]
    · exact h j i (by omega) (by omega)

private theorem L_twice_one (a : ℤ → ℚ) :
    (L^[2] a) 1 =
      (a 1 ^ 2 - a 0 * a 2) ^ 2 -
        (a 0 ^ 2 - a (-1) * a 1) * (a 2 ^ 2 - a 1 * a 3) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, L]
  norm_num

private theorem even_obstruction (m : ℕ) (hm : 1 ≤ m) : (L^[2] (row (2 * m))) 1 < 0 := by
  have hThree := even_three m hm
  have hM : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hSquare : 0 < (m : ℚ)^2 := by positivity
  have hFactor : 0 < (m : ℚ)^2 + 3 * (m : ℚ) - 1 := by linarith
  have hProduct := mul_pos hSquare hFactor
  have hThird := congrArg (fun x : ℚ => (m : ℚ) * x) hThree
  rw [L_twice_one, row_neg (2 * m) (show (-1 : ℤ) < 0 by decide)]
  simp only [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, row_nat, even_zero, even_one, even_two m hm]
  nlinarith only [hThird, hProduct]

private theorem odd_obstruction (m : ℕ) (hm : 2 ≤ m) : (L^[2] (row (2 * m + 1))) 1 < 0 := by
  have hm' : 1 ≤ m := by omega
  have hM : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hNonneg : (0 : ℚ) ≤ (m : ℚ) := by linarith
  have hSquare : (4 : ℚ) ≤ (m : ℚ)^2 := by nlinarith
  have hCube : 4 * (m : ℚ) ≤ (m : ℚ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hSquare hNonneg]
  have hBracket : 3 + 4 * (m : ℚ) - 3 * (m : ℚ)^2 - (m : ℚ)^3 < 0 := by
    linarith
  have hProduct := mul_neg_of_pos_of_neg (show 0 < (m : ℚ) + 1 by linarith) hBracket
  have hThird := congrArg (fun x : ℚ => ((m : ℚ) + 1) * x) (odd_three m hm')
  rw [L_twice_one, row_neg (2 * m + 1) (show (-1 : ℤ) < 0 by decide)]
  simp only [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, row_nat, odd_zero, odd_one, odd_two m hm']
  nlinarith only [hThird, hProduct]

private theorem necklace_one : necklace 1 = 1 + X := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, necklace_odd, necklace_even]
  norm_num [← C_add]

private theorem necklace_three :
    necklace 3 = 1 + C (2 : ℚ) * X + C (2 : ℚ) * X ^ 2 + X ^ 3 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, necklace_odd, necklace_even]
  simp only [pow_one]
  have hTwo : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
  rw [hTwo]
  have hHalf : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
    change C (1 / 2 : ℚ) * C (2 : ℚ) = 1
    rw [← map_mul]
    norm_num
  linear_combination (1 + X) * (1 + X + X ^ 2) * hHalf

private theorem row_one_data (i : ℤ) : L (row 1) i = row 1 i ∧ 0 ≤ row 1 i := by
  by_cases hi : i < 0 ∨ (1 : ℤ) < i
  · rw [L_outside (fun _ ho => row_outside 1 ho) hi, row_outside 1 hi]
    exact ⟨rfl, le_refl _⟩
  have hlo : 0 ≤ i := by omega
  have hhi : i ≤ 1 := by omega
  interval_cases i <;>
    norm_num [L, row, necklace_one, coeff_add, coeff_one, coeff_X]

private theorem row_three_data (i : ℤ) : L (row 3) i = row 3 i ∧ 0 ≤ row 3 i := by
  by_cases hi : i < 0 ∨ (3 : ℤ) < i
  · rw [L_outside (fun _ ho => row_outside 3 ho) hi, row_outside 3 hi]
    exact ⟨rfl, le_refl _⟩
  have hlo : 0 ≤ i := by omega
  have hhi : i ≤ 3 := by omega
  interval_cases i <;>
    norm_num [L, row, necklace_three, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]

private theorem infinitelyLogConcave_of_fixed {a : ℤ → ℚ}
    (h : ∀ i, L a i = a i ∧ 0 ≤ a i) : InfinitelyLogConcave a := by
  intro j i
  have hj : L^[j] a = a := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, funext (fun k => (h k).1)]
  rw [hj]
  exact (h i).2

private theorem second_iterate_negative (t : ℕ) (ht : 0 < t)
    (hOne : t ≠ 1) (hThree : t ≠ 3) : (L^[2] (row t)) 1 < 0 := by
  have hResidue : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hResidue with hEven | hOdd
  · have ht' : t = 2 * (t / 2) := by omega
    have hm : 1 ≤ t / 2 := by omega
    rw [ht']
    exact even_obstruction (t / 2) hm
  · have ht' : t = 2 * (t / 2) + 1 := by omega
    have hm : 2 ≤ t / 2 := by omega
    rw [ht']
    exact odd_obstruction (t / 2) hm

/-- Among positive indices, exactly the two fixed rows are infinitely log-concave. -/
private theorem classification (t : ℕ) (ht : 0 < t) :
    InfinitelyLogConcave (row t) ↔ t = 1 ∨ t = 3 := by
  constructor
  · intro h
    by_contra hSmall
    have hOne : t ≠ 1 := fun ht => hSmall (Or.inl ht)
    have hThree : t ≠ 3 := fun ht => hSmall (Or.inr ht)
    exact (not_lt_of_ge (h 2 1)) (second_iterate_negative t ht hOne hThree)
  · rintro (rfl | rfl)
    · exact infinitelyLogConcave_of_fixed row_one_data
    · exact infinitelyLogConcave_of_fixed row_three_data

/-- Problem 3.6 fails already at the row of index two. -/
theorem result : ¬ claim := by
  intro h
  have hRow := (infinitelyLogConcave_iff_bounded 2).mpr
    (fun j i hlo hhi => h 2 j i (by decide) hlo hhi)
  have hTwo := (classification 2 (by decide)).mp hRow
  omega

end D5.S3.Combinatorics.NecklaceRows.AmdeberhanCanMollProblem36
