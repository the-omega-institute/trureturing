/- GID: D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction
   mirror-E: none(waiver:finite-positive-source-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.claim; result=D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.result; claim=D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.claim
   digest: A fixed positive even source violates second Laguerre positivity at every degree at least four. -/

import D5.S3.Zeros.Jensen.JensenPolynomialObstruction
import D5.S3.Zeros.Symmetry.RolleCriticalDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.PositiveSourceLaguerreObstruction

open Polynomial
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open D5.S3.Zeros.Symmetry.RolleCriticalDefect
open scoped BigOperators

/-- The even moments of the paired atomic source with masses `w i / 2` at `±a i`. -/
def sourceMoment {n : ℕ} (w a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i / 2 * (a i ^ (2 * k) + (-a i) ^ (2 * k))

/-- The even-square Jensen row, with shift zero, factorial coefficients and scale `1/d`. -/
def sourceJensen {n : ℕ} (w a : Fin n → ℝ) (d : ℕ) : ℝ[X] :=
  (jensenPolynomial (fun k => (k.factorial : ℝ) *
      (sourceMoment w a k / ((2 * k).factorial : ℝ))) d 0).comp
    (C ((d : ℝ)⁻¹) * X)

/-- Every finite positive even probability source has some degree at least
four with a nonnegative second Laguerre value at the origin. -/
def claim : Prop :=
  ∀ (n : ℕ) (w a : Fin n → ℝ),
    (∀ i, 0 < w i) → (∑ i, w i) = 1 →
      ∃ d : ℕ, 4 ≤ d ∧
        0 ≤ (secondLaguerreNumerator (sourceJensen w a d)).eval 0

private theorem source_coeff {n : ℕ} (w a : Fin n → ℝ) (d k : ℕ) :
    (sourceJensen w a d).coeff k =
      (d.descFactorial k : ℝ) / (d : ℝ) ^ k *
        (sourceMoment w a k / ((2 * k).factorial : ℝ)) := by
  have hs : sourceJensen w a d = ∑ j ∈ Finset.range (d + 1),
      C ((d.descFactorial j : ℝ) / (d : ℝ) ^ j *
        (sourceMoment w a j / ((2 * j).factorial : ℝ))) * X ^ j := by
    unfold sourceJensen jensenPolynomial
    simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, Nat.zero_add]
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    simp [Nat.descFactorial_eq_factorial_mul_choose, div_eq_mul_inv,
      mul_comm, mul_left_comm]
  rw [hs]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · simp [Finset.mem_range, hk]
  · simp [Finset.mem_range, hk,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]

private theorem derivative_zero {n : ℕ} (w a : Fin n → ℝ) (d k : ℕ) :
    (derivative^[k] (sourceJensen w a d)).eval 0 =
      (k.factorial : ℝ) * ((d.descFactorial k : ℝ) / (d : ℝ) ^ k *
        (sourceMoment w a k / ((2 * k).factorial : ℝ))) := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp only [Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul, source_coeff]

private def weights : Fin 2 → ℝ := ![1 / 82, 81 / 82]
private def radii : Fin 2 → ℝ := ![3, 1]

private theorem atomic_negative (n : ℕ) :
    (secondLaguerreNumerator (sourceJensen weights radii (n + 4))).eval 0 < 0 := by
  let p := sourceJensen weights radii (n + 4)
  have hjet (k : ℕ) : (derivative^[k] p).eval 0 =
      (k.factorial : ℝ) * (((n + 4).descFactorial k : ℝ) / (n + 4 : ℝ) ^ k *
        (sourceMoment weights radii k / ((2 * k).factorial : ℝ))) := by
    simpa only [p, Nat.cast_add, Nat.cast_ofNat] using
      derivative_zero weights radii (n + 4) k
  have hd : (n + 4 : ℝ) ≠ 0 := by positivity
  have hj0 := hjet 0
  have hj1 := hjet 1
  have hj2 := hjet 2
  have hj3 := hjet 3
  have hj4 := hjet 4
  have hs1 : n + 4 - 1 = n + 3 := by omega
  have hs2 : n + 4 - 2 = n + 2 := by omega
  have hs3 : n + 4 - 3 = n + 1 := by omega
  norm_num [sourceMoment, weights, radii, Fin.sum_univ_two,
    Nat.descFactorial_succ, hs1, hs2, hs3, Nat.cast_add] at hj0 hj1 hj2 hj3 hj4
  have he : (secondLaguerreNumerator p).eval 0 =
      -27 * (n + 3 : ℝ) * (892 * (n : ℝ) ^ 2 + 6456 * n + 6509) /
        (470680 * (n + 4 : ℝ) ^ 3) := by
    simp only [secondLaguerreNumerator, eval_add, eval_sub, eval_mul, eval_C, eval_pow]
    change 3 * (derivative^[2] p).eval 0 ^ 2 -
      4 * (derivative^[1] p).eval 0 * (derivative^[3] p).eval 0 +
      (derivative^[0] p).eval 0 * (derivative^[4] p).eval 0 = _
    rw [hj0, hj1, hj2, hj3, hj4]
    field_simp [hd]
    <;> ring
  change (secondLaguerreNumerator p).eval 0 < 0
  rw [he]
  apply div_neg_of_neg_of_pos
  · have hq : 0 < 892 * (n : ℝ) ^ 2 + 6456 * n + 6509 := by positivity
    have hn : 0 < (n + 3 : ℝ) := by positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hn) hq
  · positivity

/-- No degree at least four makes source positivity alone a supplier for the
second Laguerre inequality: the same four atoms obstruct every such degree. -/
theorem result : ¬ claim := by
  intro h
  have hw : ∀ i, 0 < weights i := by
    intro i
    fin_cases i <;> norm_num [weights]
  have hm : (∑ i, weights i) = 1 := by norm_num [weights, Fin.sum_univ_two]
  obtain ⟨d, hd, hp⟩ := h 2 weights radii hw hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hn := atomic_negative n
  rw [Nat.add_comm 4 n] at hp
  exact (not_le_of_gt hn) hp

#print axioms result

end D5.S3.Weil.CayleyLaguerre.PositiveSourceLaguerreObstruction
