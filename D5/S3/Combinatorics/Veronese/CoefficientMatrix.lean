/- GID: D5/S3/Combinatorics/Veronese/CoefficientMatrix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/CoefficientMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact support and positive powers of Veronese determining matrices. -/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

The determining matrix is a principal tail of the full Veronese coefficient matrix.
The support of its entries is the entire feasible interval of digit sums. This gives
positive entries on the three central diagonals and eventual entrywise positivity of
matrix powers.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Veronese

open Polynomial
open scoped BigOperators

/-- The polynomial with one term for each base-`b` digit. -/
noncomputable def digitPolynomial (b : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range b, X ^ k

/-- The coefficient of the digit polynomial power, extended to negative indices by zero. -/
noncomputable def digitCoefficient (b m : ℕ) (e : ℤ) : ℕ :=
  if 0 ≤ e then ((digitPolynomial b) ^ m).coeff e.toNat else 0

private theorem digitPolynomial_coeff (b a : ℕ) (ha : a < b) :
    (digitPolynomial b).coeff a = 1 := by
  unfold digitPolynomial
  rw [finsetSum_coeff, Finset.sum_eq_single a]
  · simp
  · intro k _ hk
    simp [coeff_X_pow, Ne.symm hk]
  · simp [ha]

private theorem digitPolynomial_pow_coeff_pos (b m n : ℕ) (hb : 1 ≤ b)
    (hn : n ≤ m * (b - 1)) : 0 < ((digitPolynomial b) ^ m).coeff n := by
  induction m generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    simp [he]
  | succ m ih =>
    let a := min n (b - 1)
    let c := n - a
    have ha : a < b := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hca : c + a = n := Nat.sub_add_cancel (min_le_left _ _)
    have hc : c ≤ m * (b - 1) := by
      rw [Nat.succ_mul] at hn
      rcases le_total n (b - 1) with h | h
      · simp [c, a, min_eq_left h]
      · simp only [c, a, min_eq_right h]
        omega
    rw [pow_succ, coeff_mul]
    have hmem : (c, a) ∈ Finset.antidiagonal n := by simpa using hca
    have hterm := Finset.single_le_sum (f := fun x : ℕ × ℕ =>
      ((digitPolynomial b) ^ m).coeff x.1 * (digitPolynomial b).coeff x.2)
      (fun _ _ => Nat.zero_le _) hmem
    rw [digitPolynomial_coeff b a ha, Nat.mul_one] at hterm
    exact (ih c hc).trans_le hterm

private theorem digitPolynomial_natDegree_le (b : ℕ) :
    (digitPolynomial b).natDegree ≤ b - 1 := by
  unfold digitPolynomial
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [natDegree_X_pow]
  exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)

/-- Every feasible integer digit sum occurs, and coefficients outside the feasible interval
vanish. -/
theorem digitCoefficient_pos_iff (b m : ℕ) (e : ℤ) (hb : 1 ≤ b) :
    0 < digitCoefficient b m e ↔ 0 ≤ e ∧ e ≤ (m : ℤ) * ((b : ℤ) - 1) := by
  have hcast : (↑(m * (b - 1)) : ℤ) = (m : ℤ) * ((b : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hb, Nat.cast_one]
  by_cases he : 0 ≤ e
  · rw [digitCoefficient, ite_eq_left he, ← hcast]
    have hindex : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
    constructor
    · intro hpos
      refine ⟨he, ?_⟩
      by_contra! hgt
      have hdeg := natDegree_pow_le_of_le m (digitPolynomial_natDegree_le b)
      have hlt : ((digitPolynomial b) ^ m).natDegree < e.toNat := by omega
      exact (Nat.ne_of_gt hpos) (coeff_eq_zero_of_natDegree_lt hlt)
    · rintro ⟨_, hle⟩
      exact digitPolynomial_pow_coeff_pos b m e.toNat hb (by omega)
  · simp [digitCoefficient, he]

/-- The determining matrix on one-based indices `1, …, m-r-1`, stored using `Fin`. -/
noncomputable def determiningMatrix (b m r : ℕ) : Matrix (Fin (m - r - 1)) (Fin (m - r - 1)) ℝ :=
  Matrix.of fun i j =>
    digitCoefficient b m ((b : ℤ) * ((r : ℤ) + i.val + 1) - ((r : ℤ) + j.val + 1))

/-- The indices of the tail beginning at offset `r` inside the full determining matrix. -/
def tailEmbedding (m r : ℕ) : Fin (m - r - 1) ↪o Fin (m - 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨r + i.val, by have := i.isLt; omega⟩)
    (by
      intro i j hij
      exact Nat.add_lt_add_left hij r)

/-- The determining matrix is the corresponding principal tail of the full matrix. -/
theorem determiningMatrix_eq_submatrix (b m r : ℕ) :
    determiningMatrix b m r =
      (determiningMatrix b m 0).submatrix (tailEmbedding m r) (tailEmbedding m r) := by
  ext i j
  simp [determiningMatrix, tailEmbedding, Nat.cast_add]

private theorem determiningMatrix_nonneg (b m r : ℕ) (i j : Fin (m - r - 1)) :
    0 ≤ determiningMatrix b m r i j := by
  change 0 ≤ (↑(digitCoefficient _ _ _) : ℝ)
  exact Nat.cast_nonneg _

/-- The main diagonal and both first off-diagonals are strictly positive, including at base two. -/
theorem determiningMatrix_band_pos (b m r : ℕ) (hb : 2 ≤ b) (i j : Fin (m - r - 1))
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    0 < determiningMatrix b m r i j := by
  change 0 < (↑(digitCoefficient b m
    ((b : ℤ) * ((r : ℤ) + i.val + 1) - ((r : ℤ) + j.val + 1))) : ℝ)
  apply Nat.cast_pos.mpr
  apply (digitCoefficient_pos_iff b m _ (by omega)).mpr
  have hb' : 0 ≤ (b : ℤ) - 1 := by omega
  have hi := i.isLt
  have hlo : 0 ≤ ((r : ℤ) + i.val) * ((b : ℤ) - 1) :=
    mul_nonneg (by omega) hb'
  have hhi : 0 ≤ ((m : ℤ) - r - i.val - 2) * ((b : ℤ) - 1) :=
    mul_nonneg (by omega) hb'
  constructor <;> nlinarith

private theorem determiningMatrix_pow_nonneg (b m r n : ℕ) (i j : Fin (m - r - 1)) :
    0 ≤ (determiningMatrix b m r ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (ih i k) (determiningMatrix_nonneg b m r k j)

private theorem determiningMatrix_pow_pos_of_distance (b m r : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (i j : Fin (m - r - 1)) (hij : i.val ≤ j.val + n) (hji : j.val ≤ i.val + n) :
    0 < (determiningMatrix b m r ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    have he : i = j := Fin.ext (by omega)
    simp [he]
  | succ n ih =>
    have hstep (k : Fin (m - r - 1)) (hik : i.val ≤ k.val + n)
        (hki : k.val ≤ i.val + n) (hkj : k.val ≤ j.val + 1)
        (hjk : j.val ≤ k.val + 1) :
        0 < (determiningMatrix b m r ^ (n + 1)) i j := by
      rw [pow_succ, Matrix.mul_apply]
      exact (mul_pos (ih i k hik hki) (determiningMatrix_band_pos b m r hb k j hkj hjk)).trans_le
        (Finset.single_le_sum
          (f := fun l => (determiningMatrix b m r ^ n) i l * determiningMatrix b m r l j)
          (fun l _ => mul_nonneg (determiningMatrix_pow_nonneg b m r n i l)
            (determiningMatrix_nonneg b m r l j))
          (Finset.mem_univ k))
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · have hj := j.isLt
      let k : Fin (m - r - 1) := ⟨j.val - 1, by omega⟩
      exact hstep k (by dsimp [k]; omega) (by dsimp [k]; omega)
        (by dsimp [k]; omega) (by dsimp [k]; omega)
    · exact hstep j (by omega) (by omega) (by omega) (by omega)
    · have hi := i.isLt
      let k : Fin (m - r - 1) := ⟨j.val + 1, by omega⟩
      exact hstep k (by dsimp [k]; omega) (by dsimp [k]; omega)
        (by dsimp [k]; omega) (by dsimp [k]; omega)

/-- Every power of exponent at least one less than the tail size is entrywise positive. -/
theorem determiningMatrix_pow_pos (b m r n : ℕ) (hb : 2 ≤ b) (hn : m - r - 2 ≤ n)
    (i j : Fin (m - r - 1)) : 0 < (determiningMatrix b m r ^ n) i j := by
  have hi := i.isLt
  have hj := j.isLt
  exact determiningMatrix_pow_pos_of_distance b m r hb n i j (by omega) (by omega)

end D5.S3.Combinatorics.Veronese
