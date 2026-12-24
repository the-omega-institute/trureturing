/- GID: D5/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact weighted orthogonality and normalization of the rational Racah grid. -/

/-
racah_grid_orthogonality:
  proof_shape: content
  escape_witness: The antisymmetric weighted recurrence telescopes to zero boundary flux. Self-duality also makes the squared weighted value matrix diagonal, and commutation with the zeroth row fixes each diagonal entry.
admission_basis: escape-witness
-/

import D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
import Mathlib.Data.Matrix.Mul

/-! Weighted orthogonality and squared norms of the terminating Racah polynomials. -/

namespace D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization

open Finset Matrix
open D5.S3.Quantum.Algebra.ZeitlinSixJ.Racah
open D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion

private theorem monomial_choose (r i : ℕ) :
    racahMonomial r i =
      (r.factorial : ℚ)^2 * (i.choose r : ℚ) * (Nat.choose (i+r) r : ℚ) := by
  by_cases h : r ≤ i
  · rw [racahMonomial, ite_eq_left h]
    have h₁ := congrArg (fun a : ℕ => (a : ℚ)) (Nat.choose_mul_factorial_mul_factorial h)
    have h₂ := congrArg (fun a : ℕ => (a : ℚ))
      (Nat.choose_mul_factorial_mul_factorial (show r ≤ i+r by omega))
    simp only [Nat.cast_mul, show i+r-r = i by omega] at h₁ h₂
    have hf : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (i-r))).mpr
    apply mul_left_cancel₀ hf
    linear_combination -(i.factorial : ℚ) * h₂ -
      (i.factorial : ℚ) * (Nat.choose (i+r) r : ℚ) * r.factorial * h₁
  · simp [racahMonomial, h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

private theorem polynomial_dual (k n i : ℕ) : racahPolynomial k n i = racahPolynomial k i n := by
  have padded (a b : ℕ) (ha : a ≤ max n i) :
      racahPolynomial k a b =
        1 + ∑ r ∈ range (max n i), racahCoefficient k a (r+1) * racahMonomial (r+1) b := by
    unfold racahPolynomial
    congr 1
    apply sum_subset (range_mono ha)
    intro r _ hr
    have hr' : a < r+1 := by simp only [mem_range, not_lt] at hr; omega
    simp [racahCoefficient, Nat.choose_eq_zero_of_lt hr']
  rw [padded n i (le_max_left _ _), padded i n (le_max_right _ _)]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [monomial_choose, monomial_choose]
  unfold racahCoefficient
  ring

private theorem cross_orthogonal (k n m : ℕ) (hn : n < k) (hm : m < k) (hne : n ≠ m) :
    ∑ i ∈ range k, (2*(i : ℚ)+1)*racahPolynomial k n i*racahPolynomial k m i = 0 := by
  let f := racahPolynomial k n
  let g := racahPolynomial k m
  let edge (i : ℕ) : ℚ := i * ((k : ℚ)^2 - i^2)
  let flux (i : ℕ) := edge i * (f i * g (i-1) - g i * f (i-1))
  let eigenvalue (r : ℕ) : ℚ := r * (r+1)
  have hflux (i : ℕ) :
      (2*(eigenvalue n-eigenvalue m))*((2*(i : ℚ)+1)*f i*g i) = flux i - flux (i+1) := by
    have hf := racah_polynomial_recurrence k n i hn
    have hg := racah_polynomial_recurrence k m i hm
    change _ = edge i * (f i * g (i-1) - g i * f (i-1)) -
      edge (i+1) * (f (i+1) * g (i+1-1) - g (i+1) * f (i+1-1))
    simp only [edge, eigenvalue, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    dsimp only [f, g]
    linear_combination -racahPolynomial k m i * hf + racahPolynomial k n i * hg
  have hsum :
      (2*(eigenvalue n-eigenvalue m))*(∑ i ∈ range k, (2*(i : ℚ)+1)*f i*g i) = 0 := by
    rw [mul_sum, sum_congr rfl (fun i _ => hflux i)]
    calc
      _ = -(∑ i ∈ range k, (flux (i+1) - flux i)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl (fun i _ => (neg_sub _ _).symm)
      _ = 0 := by rw [sum_range_sub]; simp [flux, edge]
  have heigenvalue : eigenvalue n ≠ eigenvalue m := by
    have hs : (n : ℚ) + m + 1 ≠ 0 := by positivity
    have hd : (n : ℚ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    intro he
    apply (mul_ne_zero hd hs)
    dsimp [eigenvalue] at he
    linear_combination he
  exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr heigenvalue))

/-- The Racah values on the entire Casimir grid have diagonal weighted Gram matrix. -/
theorem racah_grid_orthogonality (k n m : ℕ) (hn : n < k) (hm : m < k) :
    ∑ i ∈ range k, (2*(i : ℚ)+1)*racahPolynomial k n i*racahPolynomial k m i =
      if n = m then (k : ℚ)^2 / (2*(n : ℚ)+1) else 0 := by
  by_cases hnm : n = m
  · subst m
    rw [ite_eq_left rfl]
    let weight (i : ℕ) : ℚ := 2*(i : ℚ)+1
    let gram (a b : ℕ) := ∑ i ∈ range k,
      weight i * racahPolynomial k a i * racahPolynomial k b i
    let M : Matrix (Fin k) (Fin k) ℚ := fun a b => racahPolynomial k a b * weight b
    let d (a : Fin k) := gram a a * weight a
    have hmul (a b : Fin k) : (M * M) a b = gram a b * weight b := by
      change (M * M) a b = (∑ i ∈ range k,
        weight i * racahPolynomial k a i * racahPolynomial k b i) * weight b
      rw [Matrix.mul_apply, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [M, gram]
      rw [polynomial_dual k (i : ℕ) (b : ℕ)]
      ring
    have hdiag : M * M = Matrix.diagonal d := by
      ext a b
      by_cases hab : a = b
      · subst b
        simp [hmul, d]
      · have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
        simp [hmul, Matrix.diagonal_apply_ne _ hab,
          show gram a b = 0 from cross_orthogonal k a b a.isLt b.isLt hne]
    let zero : Fin k := ⟨0, by omega⟩
    let rank : Fin k := ⟨n, hn⟩
    have hcomm : Matrix.diagonal d * M = M * Matrix.diagonal d := by
      rw [← hdiag, mul_assoc]
    have hentry := congrArg (fun A : Matrix (Fin k) (Fin k) ℚ => A zero rank) hcomm
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    have hz : M zero rank = weight n := by simp [M, zero, rank, racahPolynomial]
    rw [hz, mul_comm (weight n)] at hentry
    have hw : weight n ≠ 0 := by dsimp [weight]; positivity
    have hconst : d zero = d rank := mul_right_cancel₀ hw hentry
    have hweights (s : ℕ) : ∑ i ∈ range s, weight i = (s : ℚ)^2 := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [sum_range_succ, ih, Nat.cast_succ]
        dsimp [weight]
        ring
    have hzero : d zero = (k : ℚ)^2 := by
      simpa [d, gram, zero, racahPolynomial, show weight 0 = 1 by norm_num [weight]]
        using hweights k
    apply (eq_div_iff hw).mpr
    exact hconst.symm.trans hzero
  · simpa only [ite_eq_right hnm] using cross_orthogonal k n m hn hm hnm

end D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization
