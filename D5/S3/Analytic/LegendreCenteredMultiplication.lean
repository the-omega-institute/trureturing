/- GID: D5/S3/Analytic/LegendreCenteredMultiplication
   generality: G
   mirror-B: D5/B/S3/Analytic/LegendreCenteredMultiplication
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.ShiftedLegendre]
   utility: none
   digest: Centered multiplication couples adjacent Legendre modes and one determinant column. -/

import D5.S3.Analytic.PolynomialL2Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Centered multiplication of normalized shifted Legendre modes

On an affine interval, centered multiplication couples adjacent degrees. On the
occupied determinant, repeated columns vanish, leaving the positive coefficient
of the replacement in the last column. The identity holds at every real tuple.
-/

noncomputable section

open Polynomial Finset
open D5.S3.Analytic.PolynomialL2Derivative

namespace D5.S3.Analytic.LegendreCenteredMultiplication

private def binomial (n k : ℕ) : ℂ := (n.choose k : ℂ) * ((n + k).choose k : ℂ)

private lemma binomial_degree_step (n k : ℕ) (hk : k ≤ n + 1) :
    binomial (n + 1) k * ((n : ℂ) + 1 - k) =
      binomial n k * ((n : ℂ) + k + 1) := by
  have h₁ := congrArg (fun a : ℕ => (a : ℂ)) (Nat.choose_mul_succ_eq n k)
  have h₂ := congrArg (fun a : ℕ => (a : ℂ)) (Nat.choose_mul_succ_eq (n+k) k)
  rw [show n + k + 1 - k = n + 1 by omega] at h₂
  rw [show n + k + 1 = n + 1 + k by omega] at h₂
  push_cast [Nat.cast_sub hk] at h₁ h₂
  unfold binomial
  apply mul_left_cancel₀ (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)
  linear_combination -((n : ℂ) + k + 1) * ((n + k).choose k : ℂ) * h₁ -
    ((n + 1).choose k : ℂ) * ((n : ℂ) + 1 - k) * h₂

private lemma binomial_index_step (n k : ℕ) (hk : k ≤ n) :
    binomial n (k + 1) * ((k : ℂ) + 1) ^ 2 =
      binomial n k * ((n : ℂ) - k) * ((n : ℂ) + k + 1) := by
  have h₁ := congrArg (fun a : ℕ => (a : ℂ)) (Nat.choose_succ_right_eq n k)
  have h₂ := congrArg (fun a : ℕ => (a : ℂ)) (Nat.add_one_mul_choose_eq (n+k) k)
  rw [show n + k + 1 = n + (k + 1) by omega] at h₂
  push_cast [Nat.cast_sub hk] at h₁ h₂
  unfold binomial
  linear_combination ((k : ℂ) + 1) * ((n + (k + 1)).choose (k + 1) : ℂ) * h₁ -
    (n.choose k : ℂ) * ((n : ℂ) - k) * h₂

private lemma binomial_zero_of_lt {n k : ℕ} (hk : n < k) : binomial n k = 0 := by
  simp [binomial, Nat.choose_eq_zero_of_lt hk]

private lemma binomial_recurrence (n k : ℕ) :
    (2 * ((n : ℂ) + 1) + 1) * (binomial (n + 1) (k + 1) + 2 * binomial (n + 1) k) =
      ((n : ℂ) + 2) * binomial (n + 2) (k + 1) +
        ((n : ℂ) + 1) * binomial n (k + 1) := by
  by_cases hk : k ≤ n
  · have hu := binomial_degree_step (n + 1) (k + 1) (by omega)
    have hl := binomial_degree_step n (k + 1) (by omega)
    have hi := binomial_index_step (n + 1) k (by omega)
    push_cast at hu hl hi
    have ha : (n : ℂ) + 1 - k ≠ 0 := by
      have h : k ≤ n + 1 := by omega
      rw [← Nat.cast_succ, ← Nat.cast_sub h]
      exact_mod_cast (show n + 1 - k ≠ 0 by omega)
    have hb : (n : ℂ) + k + 2 ≠ 0 := by
      exact_mod_cast (show n + k + 2 ≠ 0 by omega)
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linear_combination -(((n : ℂ) + 2) * ((n : ℂ) + k + 2)) * hu +
      (((n : ℂ) + 1) * ((n : ℂ) + 1 - k)) * hl - (2 * (2 * (n : ℂ) + 3)) * hi
  · by_cases he : k = n + 1
    · subst k
      rw [binomial_zero_of_lt (by omega : n + 1 < n + 1 + 1),
        binomial_zero_of_lt (by omega : n < n + 1 + 1)]
      have hu := binomial_degree_step (n + 1) (n + 1) (by omega)
      have hi := binomial_index_step (n + 2) (n + 1) (by omega)
      push_cast at hu hi
      have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
      apply mul_left_cancel₀ hn
      linear_combination -(2 * ((n : ℂ) + 2)) * hu - hi
    · rw [binomial_zero_of_lt (by omega : n + 1 < k + 1),
        binomial_zero_of_lt (by omega : n + 1 < k),
        binomial_zero_of_lt (by omega : n + 2 < k + 1),
        binomial_zero_of_lt (by omega : n < k + 1)]
      ring

private lemma shifted_coeff (n k : ℕ) :
    (legendreC n).coeff k = (-1 : ℂ) ^ k * binomial n k := by
  rw [coeff_legendreC, binomial, Nat.choose_symm_add]
  ring

private lemma shifted_recurrence (n : ℕ) :
    C (2 * ((n : ℂ) + 1) + 1) * (1 - C 2 * X) * legendreC (n + 1) =
      C ((n : ℂ) + 2) * legendreC (n + 2) + C ((n : ℂ) + 1) * legendreC n := by
  rw [mul_assoc, sub_mul, one_mul, mul_assoc]
  ext k
  simp only [coeff_C_mul, coeff_sub, coeff_add]
  cases k with
  | zero => simp [shifted_coeff, binomial]; ring
  | succ k =>
    rw [coeff_X_mul]
    simp only [shifted_coeff, pow_succ]
    linear_combination -((-1 : ℂ) ^ k) * binomial_recurrence n k

/-- The off-diagonal coefficient on an interval of unit length. -/
def coupling (k : ℕ) : ℝ :=
  (k : ℝ) / (2 * Real.sqrt (4 * (k : ℝ) ^ 2 - 1))

private lemma sqrt_weight_pos (n : ℕ) : 0 < Real.sqrt (weight n) := by
  apply Real.sqrt_pos.2
  unfold weight
  positivity

private lemma coupling_succ (n : ℕ) :
    2 * coupling (n + 1) * (Real.sqrt (weight n) * Real.sqrt (weight (n + 1))) =
      (n : ℝ) + 1 := by
  have h₁ : 0 ≤ weight n := by unfold weight; positivity
  have h₂ : 4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1 = weight n * weight (n + 1) := by
    unfold weight
    push_cast
    ring
  have h₃ := mul_pos (sqrt_weight_pos n) (sqrt_weight_pos (n + 1))
  rw [coupling, h₂, Real.sqrt_mul h₁]
  push_cast
  field_simp
  exact div_self h₃.ne'

private def signedMode (n : ℕ) (x : ℂ) : ℂ := (-1) ^ n * (legendreC n).eval x

private lemma signed_recurrence (n : ℕ) (x : ℂ) :
    (2 * (n : ℂ) + 1) * (2 * x - 1) * signedMode n x =
      ((n : ℂ) + 1) * signedMode (n + 1) x + (n : ℂ) * signedMode (n - 1) x := by
  cases n with
  | zero =>
    norm_num [signedMode, legendreC, shiftedLegendre, Finset.sum_range_succ]
    ring
  | succ n =>
    have he := congrArg (Polynomial.eval x) (shifted_recurrence n)
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_add] at he
    simp only [signedMode, Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    linear_combination ((-1 : ℂ) ^ n) * he

/-- The normalized mode with positive leading coefficient for positive length. -/
def mode (c h : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  (↑(Real.sqrt (weight n) / Real.sqrt h) : ℂ) *
    ((-1) ^ n * (legendreC n).eval (↑((v - c) / h + 1 / 2) : ℂ))

/-- On a positive-length interval, centered multiplication has two adjacent modes.
At degree zero the lower coefficient vanishes. The identity is polynomial in `v`. -/
theorem centered_mul_mode (c h : ℝ) (hh : 0 < h) (j : ℕ) (v : ℝ) :
    ((v - c : ℝ) : ℂ) * mode c h j v =
      (↑(h * coupling (j + 1)) : ℂ) * mode c h (j + 1) v +
        (↑(h * coupling j) : ℂ) * mode c h (j - 1) v := by
  let x : ℂ := ↑((v - c) / h + 1 / 2 : ℝ)
  let a (n : ℕ) : ℂ := ↑(Real.sqrt (weight n))
  let b : ℂ := ↑(Real.sqrt h)
  have ha : a j ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_weight_pos j).ne'
  have hw : a j ^ 2 = 2 * (j : ℂ) + 1 := by
    dsimp [a]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by unfold weight; positivity)]
    simp [weight]
  have hx : (h : ℂ) * (2 * x - 1) = 2 * ((v - c : ℝ) : ℂ) := by
    dsimp [x]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring
  have hcouple (n : ℕ) : 2 * (↑(coupling (n + 1)) : ℂ) * (a n * a (n + 1)) =
      (n : ℂ) + 1 := by
    simpa [a, Complex.ofReal_mul, Complex.ofReal_add] using
      congrArg (fun t : ℝ => (t : ℂ)) (coupling_succ n)
  have hlo : 2 * (↑(coupling j) : ℂ) * (a j * a (j - 1)) = (j : ℂ) := by
    cases j with
    | zero => simp [coupling]
    | succ n => simpa [mul_comm (a n) (a (n + 1))] using hcouple n
  have he := signed_recurrence j x
  unfold mode
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  change (↑(v - c) : ℂ) * (a j / b * signedMode j x) =
    (h : ℂ) * (↑(coupling (j + 1)) : ℂ) * (a (j + 1) / b * signedMode (j + 1) x) +
      (h : ℂ) * (↑(coupling j) : ℂ) * (a (j - 1) / b * signedMode (j - 1) x)
  have hclear : (↑(v - c) : ℂ) * a j * signedMode j x =
      (h : ℂ) * (↑(coupling (j + 1)) : ℂ) * a (j + 1) * signedMode (j + 1) x +
        (h : ℂ) * (↑(coupling j) : ℂ) * a (j - 1) * signedMode (j - 1) x := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha)
    linear_combination (h : ℂ) * he + 2 * (↑(v - c) : ℂ) * signedMode j x * hw -
      (2 * (j : ℂ) + 1) * signedMode j x * hx -
      (h : ℂ) * signedMode (j + 1) x * hcouple j - (h : ℂ) * signedMode (j - 1) x * hlo
  linear_combination b⁻¹ * hclear

private lemma sum_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    (∑ i, z i) * A.det = ∑ j, (A.updateCol j (fun i => z i * A i j)).det := by
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hup : (fun i => A.updateCol j (fun l => z l * A l j) (σ i) i) =
      Function.update (fun i => A (σ i) i) j (z (σ j) * A (σ j) j) := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [hup, Finset.prod_update_of_mem (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

/-- Evaluation matrix with points in rows and the first `k` modes in columns. -/
def occupiedMatrix (c h : ℝ) {k : ℕ} (v : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => mode c h j (v i)

/-- The determinant of the first `k + 1` normalized modes couples under the sum
of centered coordinates to the determinant with only its last column raised.
The last column stays in place. The tuple need not be ordered or distinct. -/
theorem centered_sum_mul_det (c h : ℝ) (hh : 0 < h) (k : ℕ)
    (v : Fin (k + 1) → ℝ) :
    (∑ i, ((v i - c : ℝ) : ℂ)) * (occupiedMatrix c h v).det =
      (↑(h * coupling (k + 1)) : ℂ) *
        ((occupiedMatrix c h v).updateCol (Fin.last k) (fun i => mode c h (k + 1) (v i))).det := by
  classical
  let A := occupiedMatrix c h v
  change _ * A.det = _ * (A.updateCol _ _).det
  have hsum : (∑ j : Fin (k + 1), if j = Fin.last k then
      (↑(h * coupling (k + 1)) : ℂ) *
        (A.updateCol (Fin.last k) (fun i => mode c h (k + 1) (v i))).det else 0) =
      (↑(h * coupling (k + 1)) : ℂ) *
        (A.updateCol (Fin.last k) (fun i => mode c h (k + 1) (v i))).det := by simp
  rw [sum_mul_det, ← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj (i : Fin (k + 1)) := centered_mul_mode c h hh j (v i)
  simp only [show (fun i => (↑(v i - c) : ℂ) * A i j) =
      (↑(h * coupling ((j : ℕ) + 1)) : ℂ) • (fun i => mode c h ((j : ℕ) + 1) (v i)) +
      (↑(h * coupling (j : ℕ)) : ℂ) • (fun i => mode c h ((j : ℕ) - 1) (v i))
    from funext hj, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have hlow : (↑(h * coupling (j : ℕ)) : ℂ) *
      (A.updateCol j (fun i => mode c h ((j : ℕ) - 1) (v i))).det = 0 := by
    by_cases hz : (j : ℕ) = 0
    · simp [hz, coupling]
    · let l : Fin (k + 1) := ⟨(j : ℕ) - 1, by omega⟩
      have hne : l ≠ j := by
        intro he
        have := congrArg Fin.val he
        dsimp [l] at this
        omega
      change _ * (A.updateCol j (fun i => A i l)).det = 0
      rw [Matrix.det_updateCol_eq_zero (M := A) hne, mul_zero]
  rw [hlow, add_zero]
  by_cases hlast : j = Fin.last k
  · subst j
    simp
  · have hjk : (j : ℕ) < k := by
      have hle := j.isLt
      have hne : (j : ℕ) ≠ k := fun he => hlast (Fin.ext he)
      omega
    let u : Fin (k + 1) := ⟨(j : ℕ) + 1, by omega⟩
    have hne : u ≠ j := by
      intro he
      have := congrArg Fin.val he
      dsimp [u] at this
      omega
    rw [ite_eq_right hlast]
    change _ * (A.updateCol j (fun i => A i u)).det = 0
    rw [Matrix.det_updateCol_eq_zero (M := A) hne, mul_zero]

end D5.S3.Analytic.LegendreCenteredMultiplication
