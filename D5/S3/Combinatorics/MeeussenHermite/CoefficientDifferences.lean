/- GID: D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MeeussenHermite/CoefficientDifferences
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The deficit coefficients of products of normalized quadratic factors have bounded forward differences, with top differences satisfying the physicists' Hermite recurrence. -/

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.MeeussenHermite

open Polynomial Finset
open scoped fwdDiff

/-- Reversal of the normalized product of q quadratic factors with b exclusions.
    The coefficient at X^d is the original coefficient of deficit d. -/
noncomputable def reciprocalProduct (b : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | q + 1 => reciprocalProduct b q * (1 + X - C (2 * (b + q : ℕ) : ℚ) * X ^ 2)

/-- Coefficients indexed by degree deficit, including zero beyond the degree. -/
noncomputable def deficit (b d q : ℕ) : ℚ :=
  (reciprocalProduct b q).coeff d

private theorem deficit_zero (b q : ℕ) : deficit b 0 q = 1 := by
  induction q with
  | zero => simp [deficit, reciprocalProduct]
  | succ q ih =>
    simp only [deficit, reciprocalProduct, coeff_mul_zero, coeff_sub, coeff_add,
      coeff_one_zero, coeff_X_zero, add_zero, coeff_C_mul, coeff_X_pow, OfNat.ofNat_ne_zero,
      ite_false, mul_zero, sub_zero, mul_one]
    exact ih

private theorem deficit_one (b q : ℕ) : deficit b 1 q = q := by
  induction q with
  | zero => simp [deficit, reciprocalProduct]
  | succ q ih =>
    simp only [deficit, reciprocalProduct, mul_sub, mul_add, mul_one, coeff_sub, coeff_add,
      coeff_mul_X, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
    simp [← deficit, deficit_zero, ih, Nat.cast_succ]

private theorem deficit_step (b d q : ℕ) :
    deficit b (d + 2) (q + 1) - deficit b (d + 2) q =
      deficit b (d + 1) q - 2 * ((b : ℚ) + q) * deficit b d q := by
  simp only [deficit, reciprocalProduct, mul_sub, mul_add, mul_one, coeff_sub, coeff_add,
    coeff_mul_X, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  simp [Nat.cast_add]
  ring

private theorem diff_const (c : ℚ) (k : ℕ) :
    (fwdDiff 1)^[k + 1] (fun _ : ℕ => c) = 0 := by
  rw [Function.iterate_succ_apply']
  simp

private theorem diff_succ (f : ℕ → ℚ) (k x : ℕ) :
    (fwdDiff 1)^[k + 1] f x =
      (fwdDiff 1)^[k] f (x + 1) - (fwdDiff 1)^[k] f x := by
  simp [Function.iterate_succ_apply', fwdDiff]

-- Discrete product rule for an affine factor.
private theorem diff_affine (b : ℚ) (f : ℕ → ℚ) (k x : ℕ) :
    (fwdDiff 1)^[k + 1] (fun q => (b + q) * f q) x =
      (b + x) * (fwdDiff 1)^[k + 1] f x +
        (k + 1 : ℕ) * (fwdDiff 1)^[k] f (x + 1) := by
  induction k generalizing x with
  | zero =>
    simp [fwdDiff, Nat.cast_add]
    ring
  | succ k ih =>
    rw [diff_succ]
    rw [ih (x + 1), ih x]
    rw [diff_succ f (k + 1) x, diff_succ f k (x + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem diff_sub (f g : ℕ → ℚ) (k : ℕ) :
    (fwdDiff 1)^[k] (f - g) = (fwdDiff 1)^[k] f - (fwdDiff 1)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    simp only [diff_succ, Pi.sub_apply, ← congrFun ih]
    ring

private theorem diff_mul_const (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    (fwdDiff 1)^[k] (fun q => c * f q) = fun q => c * (fwdDiff 1)^[k] f q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    simp only [diff_succ, congrFun ih]
    ring

private theorem diff_deficit_step (b d k x : ℕ) :
    (fwdDiff 1)^[k + 1] (deficit b (d + 2)) x =
      (fwdDiff 1)^[k] (deficit b (d + 1)) x -
        2 * (fwdDiff 1)^[k] (fun q => ((b : ℚ) + q) * deficit b d q) x := by
  rw [Function.iterate_succ_apply]
  have h : fwdDiff 1 (deficit b (d + 2)) =
      deficit b (d + 1) - fun q => 2 * (((b : ℚ) + q) * deficit b d q) := by
    ext q
    simp only [fwdDiff, Pi.sub_apply]
    rw [deficit_step]
    ring
  rw [h, diff_sub, diff_mul_const]
  rfl

/-- Every difference strictly above the deficit vanishes identically. -/
theorem deficit_diff_zero (b d k x : ℕ) (h : d < k) :
    (fwdDiff 1)^[k] (deficit b d) x = 0 := by
  induction d using Nat.strong_induction_on generalizing k x with
  | h d ih =>
    rcases d with _ | _ | d
    · rw [show deficit b 0 = fun _ => (1 : ℚ) by funext q; exact deficit_zero b q]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [diff_const]
      rfl
    · rw [show deficit b 1 = fun q => (q : ℚ) by funext q; exact deficit_one b q]
      have hfirst : fwdDiff 1 (fun q : ℕ => (q : ℚ)) = fun _ => (1 : ℚ) := by
        ext q
        simp [fwdDiff, Nat.cast_succ]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Function.iterate_succ_apply, hfirst]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [diff_const]
      rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [diff_deficit_step, ih (d + 1) (by omega) k x (by omega)]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [diff_affine, ih d (by omega) (k + 1) x (by omega),
        ih d (by omega) k (x + 1) (by omega)]
      ring

/-- The top forward difference is constant in its starting point. -/
private theorem top_diff_constant (b d x : ℕ) :
    (fwdDiff 1)^[d] (deficit b d) x = (fwdDiff 1)^[d] (deficit b d) 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hz := deficit_diff_zero b d (d + 1) x (by omega)
    rw [diff_succ, sub_eq_zero] at hz
    exact hz.trans ih

/-- The top differences of the deficit coefficients. -/
noncomputable def topDifference (b d : ℕ) : ℚ :=
  (fwdDiff 1)^[d] (deficit b d) 0

/-- Their recurrence is independent of the fixed exclusion parameter. -/
theorem topDifference_step (b d : ℕ) :
    topDifference b (d + 2) =
      topDifference b (d + 1) - 2 * (d + 1 : ℕ) * topDifference b d := by
  unfold topDifference
  rw [diff_deficit_step, diff_affine, deficit_diff_zero b d (d + 1) 0 (by omega),
    top_diff_constant b d 1]
  ring

/-- Physicists' Hermite polynomials, with the source normalization H_1 = 2X. -/
noncomputable def physicistsHermite : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * physicistsHermite (n + 1) - C (2 * (n + 1 : ℕ) : ℚ) * physicistsHermite n

/-- The surviving top difference is the Hermite value at one half. -/
theorem topDifference_hermite (b n : ℕ) :
    topDifference b n = (physicistsHermite n).eval (1 / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [topDifference, deficit_zero, physicistsHermite]
    · simp [topDifference, deficit_one, physicistsHermite, fwdDiff]
    · rw [topDifference_step, ih (n + 1) (by omega), ih n (by omega)]
      simp only [physicistsHermite, eval_sub, eval_mul, eval_X, eval_C, eval_natCast]
      norm_num
      ring

end D5.S3.Combinatorics.MeeussenHermite
