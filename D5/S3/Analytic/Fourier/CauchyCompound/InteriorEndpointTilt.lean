/- GID: D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.Basic]
   utility: none
   digest: Endpoint and tilt moments give a signed nonzero third Cauchy hook minor. -/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The endpoint and tilt factorization of the leading Cauchy hooks

Finite readout of Books #10425, equations (10), (12), (14), and (16).
The integrated mode identities and the identification of the source hook
coefficients with the finite normal-equation response are explicit premises.
-/

noncomputable section

open Matrix
open scoped BigOperators Interval

namespace D5.S3.Analytic.Fourier.CauchyCompound.InteriorEndpointTilt

/-- Upper endpoint value of a monic shifted Legendre mode, as in (13). -/
def endpoint (L U : ℝ) (n : ℕ) : ℝ := (U - L) ^ n / ((n + n).choose n : ℝ)

/-- Squared norm of a monic shifted Legendre mode, as in (13). -/
def normSq (L U : ℝ) (n : ℕ) : ℝ :=
  (U - L) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((n + n).choose n : ℝ) ^ 2)

private lemma choose_pos (n : ℕ) : 0 < ((n + n).choose n : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_left n n)

private lemma endpoint_pos {L U : ℝ} (h : L < U) (n : ℕ) : 0 < endpoint L U n :=
  div_pos (pow_pos (sub_pos.mpr h) _) (choose_pos n)

private lemma normSq_pos {L U : ℝ} (h : L < U) (n : ℕ) : 0 < normSq L U n := by
  unfold normSq
  have hd := sub_pos.mpr h
  have hc := choose_pos n
  positivity

/-- The source's positive-leading orthonormal coefficient on (1, 2). -/
def leadingCoefficient (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) + 1) * ((n + n).choose n : ℝ)

private lemma leadingCoefficient_pos (n : ℕ) : 0 < leadingCoefficient n :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (choose_pos n)

/-- Monic Legendre mode on the physical interval (L, U). -/
def monicMode (L U : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  endpoint L U n * (-1) ^ n * Polynomial.aeval ((y - L) / (U - L))
    (Polynomial.shiftedLegendre n)

private lemma shifted_eval_zero (n : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.shiftedLegendre n) = 1 := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]

private lemma monicMode_upper {L U : ℝ} (hLU : L < U) (n : ℕ) :
    monicMode L U n U = endpoint L U n := by
  unfold monicMode
  rw [div_self (sub_ne_zero.mpr hLU.ne'), Polynomial.shiftedLegendre_eval_symm n (1 : ℝ)]
  simp [shifted_eval_zero, ← pow_add, ← two_mul, pow_mul, mul_assoc]

private lemma monicMode_lower (L U : ℝ) (n : ℕ) :
    monicMode L U n L = (-1) ^ n * endpoint L U n := by
  simp [monicMode, shifted_eval_zero, mul_comm]

/-- Column degrees are numbered downwards from the top occupied degree. -/
def occupiedDegree (k j : ℕ) : ℕ := k - 1 - j

/-- Endpoint evaluation on the high modes and the surviving tilt coordinate. -/
def outputMoments (L U : ℝ) (k m : ℕ) : Matrix (Fin m) (Fin 3) ℝ :=
  fun i => ![endpoint L U (k + i), (-1) ^ i.val * endpoint L U (k + i),
    if i.val = 0 then 1 else 0]

/-- The endpoint and tilt representers in descending mode order. -/
def inputMoments (L U : ℝ) (k n : ℕ) : Matrix (Fin 3) (Fin n) ℝ :=
  fun a j => ![2 * U ^ 2 * endpoint L U (occupiedDegree k j) /
      normSq L U (occupiedDegree k j),
    2 * L ^ 2 * (-1) ^ j.val * endpoint L U (occupiedDegree k j) /
      normSq L U (occupiedDegree k j),
    if j.val = 0 then -(k : ℝ) / 2 * normSq L U k / normSq L U (k - 1) else 0] a

/-- The real interval moment at zero tilt. -/
def moment (L U : ℝ) (p q : ℝ → ℝ) : ℝ :=
  ∫ y in L..U, p y * q y

/-- The finite source equations in descending monic Legendre coordinates.
The integrated Gram and tilt identities are premises at this interface. -/
structure NormalEquations (L U : ℝ) (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop where
  gram : ∀ i j : Fin n,
    moment L U (monicMode L U (occupiedDegree k i)) (monicMode L U (occupiedDegree k j)) =
      if i = j then normSq L U (occupiedDegree k j) else 0
  tilt : ∀ (i : Fin m) (j : Fin n),
    moment L U (monicMode L U (k + i)) (fun y => y * monicMode L U (occupiedDegree k j) y) =
      if i.val = 0 ∧ j.val = 0 then normSq L U k else 0
  response : ∀ (i : Fin m) (j : Fin n),
    (∑ l : Fin n, A i l *
      moment L U (monicMode L U (occupiedDegree k l)) (monicMode L U (occupiedDegree k j))) =
      2 * U ^ 2 * (monicMode L U (k + i) U * monicMode L U (occupiedDegree k j) U) -
      2 * L ^ 2 * (monicMode L U (k + i) L * monicMode L U (occupiedDegree k j) L) -
      (k : ℝ) / 2 * moment L U (monicMode L U (k + i)) (fun y =>
        y * monicMode L U (occupiedDegree k j) y)

private lemma lower_endpoint_sign {k j : ℕ} (hj : j < k) (i : ℕ) :
    (-1 : ℝ) ^ (k + i) * (-1) ^ occupiedDegree k j = -((-1) ^ i * (-1) ^ j) := by
  have hk : k + i = i + j + 1 + occupiedDegree k j := by
    unfold occupiedDegree
    omega
  rw [hk, ← pow_add, show i + j + 1 + occupiedDegree k j + occupiedDegree k j =
    i + j + 1 + 2 * occupiedDegree k j by omega]
  rw [pow_add, pow_mul]
  norm_num [pow_add]

/-- Solve the finite real normal equations by the endpoint and tilt factorization. -/
theorem endpoint_tilt_factorization {L U : ℝ} (hLU : L < U) {k m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hn : n ≤ k) (hA : NormalEquations L U k A) :
    A = outputMoments L U k m * inputMoments L U k n := by
  ext i j
  have h := hA.response i j
  simp only [hA.gram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    monicMode_upper hLU, monicMode_lower, hA.tilt] at h
  have hs := lower_endpoint_sign (j.isLt.trans_le hn) i.val
  apply (eq_div_iff (normSq_pos hLU (occupiedDegree k j)).ne').2 at h
  rw [h]
  have hlower : (-1 : ℝ) ^ (k + i.val) * endpoint L U (k + i) *
      ((-1) ^ occupiedDegree k j * endpoint L U (occupiedDegree k j)) =
      -(((-1) ^ i.val * endpoint L U (k + i)) *
        ((-1) ^ j.val * endpoint L U (occupiedDegree k j))) := by
    linear_combination
      endpoint L U (k + i) * endpoint L U (occupiedDegree k j) * hs
  rw [hlower]
  simp only [mul_apply, Fin.sum_univ_three, outputMoments, inputMoments,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  by_cases hj : j.val = 0
  · by_cases hi : i.val = 0 <;> simp [occupiedDegree, hj, hi] <;> ring
  · simp [hj]
    ring

/-- Unit lower triangular change from high monic Legendre modes to the
residuals of the first three monomials. -/
def residualChange (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; a, 1, 0; b, c, 1]

/-- Unit upper triangular change from descending Legendre coordinates to
descending monomial coefficients. -/
def coefficientChange (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, b; 0, 1, c; 0, 0, 1]

/-- The two independent index signs and leading-coefficient factors of (10). -/
def signedHooks (k : ℕ) {m n : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin m => (-1) ^ i.val / leadingCoefficient (k + i)) * (R * A * C) *
    Matrix.diagonal (fun j : Fin n => (-1) ^ j.val * leadingCoefficient (occupiedDegree k j))

/-- The positive factor whose negative is the initial signed third minor. -/
def thirdMinorMagnitude (L U : ℝ) (k : ℕ) : ℝ :=
  8 * (k : ℝ) * U ^ 2 * L ^ 2 * normSq L U k *
    endpoint L U (k + 1) * endpoint L U (k + 2) *
    endpoint L U (k - 2) * endpoint L U (k - 3) /
    (normSq L U (k - 1) * normSq L U (k - 2) * normSq L U (k - 3)) *
    ∏ i : Fin 3, leadingCoefficient (occupiedDegree k i) / leadingCoefficient (k + i)

private theorem det_outputMoments (L U : ℝ) (k : ℕ) :
    (outputMoments L U k 3).det = 2 * endpoint L U (k + 1) * endpoint L U (k + 2) := by
  rw [Matrix.det_fin_three]
  norm_num [outputMoments]
  ring

private theorem det_inputMoments {L U : ℝ} (hLU : L < U) (k : ℕ) :
    (inputMoments L U k 3).det = -(4 * (k : ℝ) * U ^ 2 * L ^ 2 * normSq L U k *
      endpoint L U (k - 2) * endpoint L U (k - 3) /
      (normSq L U (k - 1) * normSq L U (k - 2) * normSq L U (k - 3))) := by
  rw [Matrix.det_fin_three]
  norm_num [inputMoments, occupiedDegree, Nat.sub_sub]
  field_simp [(normSq_pos hLU (k - 1)).ne', (normSq_pos hLU (k - 2)).ne',
    (normSq_pos hLU (k - 3)).ne']
  ring

/-- Equation (16) for any initial corner satisfying the source normal equations
and the two unit triangular changes, with a strict sign on physical intervals. -/
theorem signed_third_minor {L U : ℝ} (hL : 0 < L) (hLU : L < U) {k : ℕ}
    (hk : 3 ≤ k)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : NormalEquations L U k A)
    (a b c d e f : ℝ) :
    let G := signedHooks k (residualChange a b c) A (coefficientChange d e f)
    G.det = -thirdMinorMagnitude L U k ∧ G.det < 0 := by
  dsimp only
  have hdet : (signedHooks k (residualChange a b c) A (coefficientChange d e f)).det =
      -thirdMinorMagnitude L U k := by
    rw [signedHooks, endpoint_tilt_factorization hLU hk hA]
    simp only [Matrix.det_mul, Matrix.det_diagonal, det_outputMoments, det_inputMoments hLU]
    have hr : (residualChange a b c).det = 1 := by
      norm_num [Matrix.det_fin_three, residualChange]
    have hc : (coefficientChange d e f).det = 1 := by
      norm_num [Matrix.det_fin_three, coefficientChange]
    rw [hr, hc]
    norm_num [thirdMinorMagnitude, Fin.prod_univ_three]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  apply neg_lt_zero.mpr
  have hU : 0 < U := hL.trans hLU
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold thirdMinorMagnitude
  have hNumerator := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (mul_pos (mul_pos (by norm_num : 0 < (8 : ℝ)) hk') (pow_pos hU 2)) (pow_pos hL 2))
    (normSq_pos hLU k)) (endpoint_pos hLU (k + 1))) (endpoint_pos hLU (k + 2)))
    (endpoint_pos hLU (k - 2))) (endpoint_pos hLU (k - 3))
  have hDenominator := mul_pos (mul_pos (normSq_pos hLU (k - 1)) (normSq_pos hLU (k - 2)))
    (normSq_pos hLU (k - 3))
  exact mul_pos (div_pos hNumerator hDenominator)
    (Finset.prod_pos fun i _ => div_pos (leadingCoefficient_pos _) (leadingCoefficient_pos _))

/-- Every finite signed hook block with at least three initial rows and columns
has rank exactly three when the full basis conversions are invertible. -/
theorem signed_hooks_rank {L U : ℝ} (hL : 0 < L) (hLU : L < U) {k m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hnk : n ≤ k)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : NormalEquations L U k A)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.det ≠ 0) (hC : C.det ≠ 0) :
    (signedHooks k R A C).rank = 3 := by
  have hLeft : (Matrix.diagonal (fun i : Fin m =>
      (-1 : ℝ) ^ i.val / leadingCoefficient (k + i))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoefficient_pos _).ne'
  have hRight : (Matrix.diagonal (fun j : Fin n =>
      (-1 : ℝ) ^ j.val * leadingCoefficient (occupiedDegree k j))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoefficient_pos _).ne'
  rw [signedHooks, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hRight,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hLeft,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hC,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hR]
  have hA' := endpoint_tilt_factorization hLU hnk hA
  refine le_antisymm (hA' ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)) ?_
  have hcorner : A.submatrix (Fin.castLE hm : Fin 3 → Fin m) (Fin.castLE hn : Fin 3 → Fin n) =
      outputMoments L U k 3 * inputMoments L U k 3 := by
    rw [hA']
    ext i j
    rfl
  have hminor : (A.submatrix (Fin.castLE hm : Fin 3 → Fin m)
      (Fin.castLE hn : Fin 3 → Fin n)).det ≠ 0 := by
    rw [hcorner, Matrix.det_mul, det_outputMoments, det_inputMoments hLU]
    have hU : 0 < U := hL.trans hLU
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have he₁ := endpoint_pos hLU (k + 1)
    have he₂ := endpoint_pos hLU (k + 2)
    have he₃ := endpoint_pos hLU (k - 2)
    have he₄ := endpoint_pos hLU (k - 3)
    have hn₀ := normSq_pos hLU k
    have hn₁ := normSq_pos hLU (k - 1)
    have hn₂ := normSq_pos hLU (k - 2)
    have hn₃ := normSq_pos hLU (k - 3)
    exact mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))
  have h := Matrix.rank_submatrix_le A (Fin.castLE hm : Fin 3 → Fin m)
    (Fin.castLE hn : Fin 3 → Fin n)
  simpa [Matrix.rank_of_det_ne_zero hminor] using h

end D5.S3.Analytic.Fourier.CauchyCompound.InteriorEndpointTilt
