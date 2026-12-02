/- GID: D5/S1/Recurrence/Algebraic/BarryConjecture27
   generality: G
   mirror-B: D5/B/S1/Recurrence/Algebraic/BarryConjecture27
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum,
             mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse,
             mathlib/module/Mathlib.RingTheory.Polynomial.Pochhammer]
   utility: none
   digest: Barry's production gives the conjectured rising-product row polynomials. -/

/- admission_basis: open-problem-resolution (issue #37612).
   Every declaration uses pinned Mathlib and local prerequisites only.
   Direct frozen dependencies (GID + statement_id): none.
   Section 3.9: registration audit pending for the public theorems listed in
   the source-owner audit scope. -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Paul Barry, *On the partial sums of Riordan arrays*, arXiv:2108.13537v1, §8. -/

open Finset Polynomial

namespace D5.S1.Recurrence.Algebraic.BarryConjecture27

/- proof_shape: definition
   consumer/obligation: sourceBlock, pascal_mul_signedPascal
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: Pascal entries -/
def pascal (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => i.val.choose j.val

/- proof_shape: definition
   consumer/obligation: pascal_mul_signedPascal, sourceBlock_inverse, signedPascal_row
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: signed Pascal entries -/
def signedPascal (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => (-1) ^ (i.val - j.val) * (i.val.choose j.val : ℤ)

/- proof_shape: content
   consumer/obligation: sourceBlock_inverse
   prerequisites: Nat.choose_mul, Int.alternating_sum_range_choose
   direct frozen dependencies: none
   escape_witness: finite right-inverse identity via an alternating binomial convolution -/
private theorem pascal_mul_signedPascal (N : ℕ) : pascal N * signedPascal N = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin N, (i.val.choose k.val : ℤ) *
    ((-1) ^ (k.val - j.val) * (k.val.choose j.val : ℤ))) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => (i.val.choose k : ℤ) *
    ((-1) ^ (k - j.val) * (k.choose j.val : ℤ)))]
  by_cases hij : j.val ≤ i.val
  · calc
      _ = ∑ k ∈ Ico j.val (i.val + 1), (i.val.choose k : ℤ) *
            ((-1) ^ (k - j.val) * (k.choose j.val : ℤ)) := by
        symm
        apply sum_subset
        · intro k hk
          have := (mem_Ico.mp hk).2
          exact mem_range.mpr (by omega)
        · intro k hk hout
          rw [mem_Ico, not_and_or] at hout
          rcases hout with h | h
          · simp [Nat.choose_eq_zero_of_lt (show k < j.val by omega)]
          · simp [Nat.choose_eq_zero_of_lt (show i.val < k by omega)]
      _ = (i.val.choose j.val : ℤ) *
            ∑ k ∈ range (i.val - j.val + 1), ((-1) ^ k * ((i.val - j.val).choose k : ℤ)) := by
        rw [sum_Ico_eq_sum_range, show i.val + 1 - j.val = i.val - j.val + 1 by omega, mul_sum]
        apply sum_congr rfl
        intro k _
        have h := Nat.choose_mul (n := i.val) (Nat.le_add_right j.val k)
        rw [Nat.add_sub_cancel_left] at h
        have hc : (i.val.choose (j.val + k) : ℤ) * ((j.val + k).choose j.val : ℤ) =
            (i.val.choose j.val : ℤ) * ((i.val - j.val).choose k : ℤ) := by exact_mod_cast h
        rw [Nat.add_sub_cancel_left, mul_left_comm, hc]
        ring
      _ = (1 : Matrix (Fin N) (Fin N) ℤ) i j := by
        rw [Int.alternating_sum_range_choose, Matrix.one_apply]
        by_cases h : i = j
        · subst j
          simp
        · have hn : i.val - j.val ≠ 0 := by
            have hv : i.val ≠ j.val := fun hval => h (Fin.ext hval)
            omega
          simp [h, hn]
  · rw [Matrix.one_apply, ite_eq_right (fun h : i = j => hij (h ▸ le_rfl))]
    apply sum_eq_zero
    intro k _
    by_cases hik : i.val < k
    · simp [Nat.choose_eq_zero_of_lt hik]
    · simp [Nat.choose_eq_zero_of_lt (show k < j.val by omega)]

/- proof_shape: definition
   consumer/obligation: firstRowOnes, firstRowUpdate_sq, sourceBlock_inverse
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: off-diagonal first row -/
def firstRowUpdate (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if i.val = 0 ∧ j.val ≠ 0 then 1 else 0

/- proof_shape: definition
   consumer/obligation: sourceBlock, firstRowOnes_mul_sub
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: tilde-Sigma -/
/-- Barry's tilde-Sigma, with first row all ones and the other rows taken from the identity. -/
def firstRowOnes (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  1 + firstRowUpdate N

/- proof_shape: content
   consumer/obligation: firstRowOnes_mul_sub
   prerequisites: Matrix.mul_apply, Finset.sum_eq_zero
   direct frozen dependencies: none
   escape_witness: square-zero update by disjoint row/column support -/
private theorem firstRowUpdate_sq (N : ℕ) : firstRowUpdate N * firstRowUpdate N = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : k.val = 0 <;> simp [firstRowUpdate, h]

/- proof_shape: content
   consumer/obligation: sourceBlock_inverse
   prerequisites: firstRowUpdate_sq, add_mul, mul_sub
   direct frozen dependencies: none
   escape_witness: square-zero cancellation -/
private theorem firstRowOnes_mul_sub (N : ℕ) :
    firstRowOnes N * (1 - firstRowUpdate N) = 1 := by
  rw [firstRowOnes, add_mul, one_mul, mul_sub, mul_one, firstRowUpdate_sq, sub_zero]
  abel

/- proof_shape: definition
   consumer/obligation: sourceBlock_inverse, inverseRow, production
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: actual finite Pascal-times-tilde-Sigma product -/
/-- The finite principal block of the Pascal-times-tilde-Sigma matrix in §8. -/
def sourceBlock (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  pascal N * firstRowOnes N

/- proof_shape: content
   consumer/obligation: inverseRow_formula
   prerequisites: Matrix.inv_eq_right_inv, pascal_mul_signedPascal, firstRowOnes_mul_sub
   direct frozen dependencies: none
   escape_witness: explicit right-inverse product -/
theorem sourceBlock_inverse (N : ℕ) :
    (sourceBlock N)⁻¹ = (1 - firstRowUpdate N) * signedPascal N := by
  apply Matrix.inv_eq_right_inv
  rw [sourceBlock, Matrix.mul_assoc, ← Matrix.mul_assoc (firstRowOnes N),
    firstRowOnes_mul_sub, one_mul, pascal_mul_signedPascal]

/- proof_shape: definition
   consumer/obligation: rowPolynomial_coeff, signedPascal_row, rowPolynomial_mul, inverseRow, rowSum
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: encode row by coefficient polynomial -/
noncomputable def rowPolynomial {N : ℕ} (row : Fin N → ℤ) : (Polynomial ℤ) :=
  ∑ k, row k • X ^ k.val

/- proof_shape: bind-only
   consumer/obligation: signedPascal_row, inverseRow_production, rowSum_eq_iteratedRow
   prerequisites: Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_eq_single
   direct frozen dependencies: none
   escape_witness: none (coefficient normalization and zero padding) -/
theorem rowPolynomial_coeff {N : ℕ} (row : Fin N → ℤ) (k : ℕ) :
    (rowPolynomial row).coeff k = if h : k < N then row ⟨k, h⟩ else 0 := by
  rw [rowPolynomial, finsetSum_coeff]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
    · simp [coeff_X_pow]
    · intro j _ hj
      have h : k ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [coeff_X_pow, h]
    · simp
  · rw [dite_eq_right hk]
    apply sum_eq_zero
    intro j _
    have h : k ≠ j.val := by have := j.isLt; omega
    simp [coeff_X_pow, h]

/- proof_shape: bind-only
   consumer/obligation: inverseRow_formula
   prerequisites: rowPolynomial_coeff, Polynomial.coeff_X_add_C_pow
   direct frozen dependencies: none
   escape_witness: none (binomial coefficient rewrite and zero padding) -/
private theorem signedPascal_row {N : ℕ} (j : Fin N) :
    rowPolynomial (signedPascal N j) = (X - 1 : (Polynomial ℤ)) ^ j.val := by
  ext k
  rw [rowPolynomial_coeff, show (X - 1 : (Polynomial ℤ)) = X + C (-1) by simp [sub_eq_add_neg]]
  rw [Polynomial.coeff_X_add_C_pow]
  by_cases hk : k < N
  · simp [hk, signedPascal]
  · have hj := j.isLt
    simp [hk, Nat.choose_eq_zero_of_lt (show j.val < k by omega)]

/- proof_shape: bind-only
   consumer/obligation: inverseRow_formula
   prerequisites: Finset.sum_comm, Matrix.mul_apply, sum_smul, smul_sum
   direct frozen dependencies: none
   escape_witness: none. Expand the two finite sums and commute them. -/
private theorem rowPolynomial_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℤ)
    (i : Fin N) :
    rowPolynomial ((A * B) i) = ∑ j, A i j • rowPolynomial (B j) := by
  simp only [rowPolynomial, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  exact Finset.sum_comm

/- proof_shape: definition
   consumer/obligation: inverseRow_formula, inverseRow_production, productionOp
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: first row of actual inverse -/
/-- Row `r` of Barry's array `A` as a polynomial, using the actual matrix inverse. -/
noncomputable def inverseRow (r : ℕ) : (Polynomial ℤ) :=
  rowPolynomial ((sourceBlock (r + 1))⁻¹ 0)

/- proof_shape: content
   consumer/obligation: productionOp_one, productionOp_difference_pow, inverseRow_degree
   prerequisites: sourceBlock_inverse, rowPolynomial_mul, signedPascal_row, Fin.sum_univ_succ
   direct frozen dependencies: none
   escape_witness: first inverse row equals one minus the shifted powers -/
theorem inverseRow_formula (r : ℕ) :
    inverseRow r = 1 - ∑ j ∈ range r, (X - 1 : (Polynomial ℤ)) ^ (j + 1) := by
  rw [inverseRow, sourceBlock_inverse, rowPolynomial_mul]
  simp_rw [signedPascal_row]
  rw [Fin.sum_univ_succ]
  have hzero : ((1 - firstRowUpdate (r + 1) : Matrix _ _ ℤ) 0 0) = 1 := by
    simp [Matrix.sub_apply, firstRowUpdate]
  have hsucc (j : Fin r) :
      ((1 - firstRowUpdate (r + 1) : Matrix _ _ ℤ) 0 j.succ) = -1 := by
    have hne : (0 : Fin (r + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simp [Matrix.sub_apply, Matrix.one_apply_ne hne, firstRowUpdate]
  simp_rw [hzero, hsucc, one_smul, neg_one_smul, Fin.val_zero, pow_zero, Fin.val_succ]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
    Fin.sum_univ_eq_sum_range (fun j => (X - 1 : Polynomial ℤ) ^ (j + 1))]


/- proof_shape: definition
   consumer/obligation: inverseRow_production, iteratedRow_succ_coeff, generatedRow
   prerequisites: none
   direct frozen dependencies: none
   escape_witness: shifted collected inverse row with padding -/
/-- Entry `(i,k)` of Barry's production matrix, obtained by deleting row zero of `A`. -/
noncomputable def production (i k : ℕ) : ℤ :=
  if h : k < i + 2 then (sourceBlock (i + 2))⁻¹ 0 ⟨k, h⟩ else 0

/- proof_shape: bind-only
   consumer/obligation: iteratedRow_succ_coeff
   prerequisites: rowPolynomial_coeff
   direct frozen dependencies: none
   escape_witness: none (rowPolynomial_coeff applied to the inverse row) -/
private theorem inverseRow_production (i k : ℕ) :
    (inverseRow (i + 1)).coeff k = production i k :=
  rowPolynomial_coeff _ _

/- proof_shape: definition
   consumer/obligation: productionOp_monomial, productionOp_shift, iteratedRow
   prerequisites: Polynomial.lsum
   direct frozen dependencies: none
   escape_witness: linear extension on monomials -/
/-- Multiply a finite row, represented by its coefficient polynomial, by the production matrix. -/
noncomputable def productionOp : (Polynomial ℤ) →ₗ[ℤ] (Polynomial ℤ) :=
  Polynomial.lsum (fun i => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (inverseRow (i + 1)))

/- proof_shape: bind-only
   consumer/obligation: productionOp_pow, productionOp_apply
   prerequisites: Polynomial.lsum_apply, Polynomial.sum_monomial_index
   direct frozen dependencies: none
   escape_witness: none: monomial specialization -/
private theorem productionOp_monomial (i : ℕ) (a : ℤ) :
    productionOp (C a * X ^ i) = a • inverseRow (i + 1) := by
  rw [C_mul_X_pow_eq_monomial, productionOp, lsum_apply, sum_monomial_index]
  · rfl
  · simp

/- proof_shape: bind-only
   consumer/obligation: productionOp_one, productionOp_difference_pow
   prerequisites: productionOp_monomial
   direct frozen dependencies: none
   escape_witness: none: scalar one specialization -/
private theorem productionOp_pow (i : ℕ) : productionOp (X ^ i) = inverseRow (i + 1) := by
  simpa using productionOp_monomial i 1

/- proof_shape: content
   consumer/obligation: iteratedRow_ascPochhammer
   prerequisites: productionOp_pow, inverseRow_formula
   direct frozen dependencies: none
   escape_witness: the actual finite inverse yields the operator value on the unit row -/
private theorem productionOp_one : productionOp 1 = 1 + (1 - X) := by
  simpa [inverseRow_formula, Finset.sum_range_succ, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using productionOp_pow 0

/- proof_shape: content
   consumer/obligation: productionOp_shift
   prerequisites: productionOp_pow, inverseRow_formula, Finset.sum_range_succ
   direct frozen dependencies: none
   escape_witness: difference of consecutive inverse rows gives (1-X)^2(X-1)^i -/
private theorem productionOp_difference_pow (i : ℕ) :
    productionOp ((1 - X) * X ^ i) = (1 - X) ^ 2 * (X - 1) ^ i := by
  rw [sub_mul, one_mul, ← pow_succ', map_sub, productionOp_pow, productionOp_pow,
    inverseRow_formula (i + 1), inverseRow_formula (i + 1 + 1),
    Finset.sum_range_succ (n := i + 1)]
  calc
    _ = (X - 1 : (Polynomial ℤ)) ^ (i + 1 + 1) := by abel
    _ = _ := by rw [pow_succ, pow_succ]; ring

/- proof_shape: content
   consumer/obligation: iteratedRow_ascPochhammer
   prerequisites: productionOp_difference_pow, Polynomial.induction_on', map_add, map_smul
   direct frozen dependencies: none
   escape_witness: monomial identity extended by polynomial induction -/
private theorem productionOp_shift (f : (Polynomial ℤ)) :
    productionOp ((1 - X) * f) = (1 - X) ^ 2 * f.comp (X - 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_comp, mul_add]
  | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul,
        productionOp_difference_pow]
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_comp, C_comp, pow_comp, X_comp]
      ring

/- proof_shape: definition
   consumer/obligation: rising_eq_product, rising_succ, iteratedRow_ascPochhammer
   prerequisites: Polynomial.ascPochhammer
   direct frozen dependencies: none
   escape_witness: shifted rising Pochhammer -/
private noncomputable def rising (i : ℕ) : (Polynomial ℤ) :=
  (ascPochhammer ℤ i).comp (1 - X)

/- proof_shape: content
   consumer/obligation: conjecture27
   prerequisites: ascPochhammer_succ_right, Finset.prod_range_succ
   direct frozen dependencies: none
   escape_witness: rising factorial product by induction -/
private theorem rising_eq_product (i : ℕ) :
    rising i = ∏ j ∈ range i, (1 - X + C (j : ℤ)) := by
  induction i with
  | zero => simp [rising]
  | succ i ih =>
      unfold rising at *
      rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ih,
        Finset.prod_range_succ, C_eq_natCast]

/- proof_shape: bind-only
   consumer/obligation: iteratedRow_ascPochhammer
   prerequisites: ascPochhammer_succ_left, Polynomial.comp_assoc
   direct frozen dependencies: none
   escape_witness: none: composition normalization of the Mathlib recurrence -/
private theorem rising_succ (i : ℕ) :
    (1 - X) * (rising i).comp (X - 1) = rising (i + 1) := by
  unfold rising
  rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc, comp_assoc, add_comp,
    X_comp, one_comp, sub_comp, X_comp, one_comp]
  congr 2
  ring

/- proof_shape: definition
   consumer/obligation: iteratedRow_degree, iteratedRow_succ_coeff, iteratedRow_ascPochhammer
   prerequisites: productionOp
   direct frozen dependencies: none
   escape_witness: iteration from unit row -/
private noncomputable def iteratedRow : ℕ → (Polynomial ℤ)
  | 0 => 1
  | n + 1 => productionOp (iteratedRow n)

/- proof_shape: content
   consumer/obligation: iteratedRow_degree
   prerequisites: inverseRow_formula, natDegree_sum_le_of_forall_le, natDegree_pow_le_of_le
   direct frozen dependencies: none
   escape_witness: degree bound of first inverse row -/
private theorem inverseRow_degree (r : ℕ) : (inverseRow r).natDegree ≤ r := by
  rw [inverseRow_formula]
  refine (natDegree_sub_le_of_le (m := r) (n := r) (by simp) ?_).trans (max_self r).le
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hp : (X - 1 : (Polynomial ℤ)).natDegree ≤ 1 := by
    simpa using natDegree_X_sub_C_le (1 : ℤ)
  exact (natDegree_pow_le_of_le (j + 1) hp).trans (by simpa using mem_range.mp hj)

/- proof_shape: bind-only
   consumer/obligation: iteratedRow_degree, iteratedRow_succ_coeff
   prerequisites: Polynomial.as_sum_range_C_mul_X_pow', productionOp_monomial, map_sum
   direct frozen dependencies: none
   escape_witness: none. Apply linearity to the existing finite monomial expansion. -/
private theorem productionOp_apply {p : (Polynomial ℤ)} {N : ℕ} (hp : p.natDegree < N) :
    productionOp p = ∑ i ∈ range N, p.coeff i • inverseRow (i + 1) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p hp]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  exact productionOp_monomial i (p.coeff i)

/- proof_shape: content
   consumer/obligation: iteratedRow_succ_coeff, rowSum_eq_iteratedRow
   prerequisites: productionOp_apply, inverseRow_degree, Polynomial.natDegree_sum_le_of_forall_le
   direct frozen dependencies: none
   escape_witness: generated support grows by at most one via induction -/
private theorem iteratedRow_degree (n : ℕ) : (iteratedRow n).natDegree ≤ n := by
  induction n with
  | zero => simp [iteratedRow]
  | succ n ih =>
      rw [iteratedRow, productionOp_apply (Nat.lt_succ_of_le ih)]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_smul_le _ _).trans ((inverseRow_degree _).trans
        (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hi))))

/- proof_shape: bind-only
   consumer/obligation: iteratedRow_coeff
   prerequisites: Polynomial.coeff_one, iteratedRow
   direct frozen dependencies: none
   escape_witness: none: initial row coefficient -/
private theorem iteratedRow_zero_coeff (k : ℕ) :
    (iteratedRow 0).coeff k = if k = 0 then 1 else 0 := by
  simp [iteratedRow, coeff_one]

/- proof_shape: content
   consumer/obligation: iteratedRow_coeff
   prerequisites: productionOp_apply, iteratedRow_degree, inverseRow_production, finsetSum_coeff
   direct frozen dependencies: none
   escape_witness: coefficient extraction of the finite right product -/
private theorem iteratedRow_succ_coeff (n k : ℕ) :
    (iteratedRow (n + 1)).coeff k =
      ∑ i ∈ range (n + 1), (iteratedRow n).coeff i * production i k := by
  rw [iteratedRow, productionOp_apply (Nat.lt_succ_of_le (iteratedRow_degree n)), finsetSum_coeff]
  simp only [coeff_smul, inverseRow_production, smul_eq_mul]

/- proof_shape: content
   consumer/obligation: conjecture27
   prerequisites: productionOp_one, productionOp_shift, rising_succ, Finset.sum_range_succ'
   direct frozen dependencies: none
   escape_witness: all-n induction using the shifted factorial recurrence -/
private theorem iteratedRow_ascPochhammer (n : ℕ) :
    iteratedRow n = 1 + (1 - X) * ∑ i ∈ range n, rising i := by
  induction n with
  | zero => simp [iteratedRow]
  | succ n ih =>
      rw [iteratedRow, ih, map_add, productionOp_one, productionOp_shift]
      rw [show (1 - X : (Polynomial ℤ)) ^ 2 = (1 - X) * (1 - X) by ring, mul_assoc]
      rw [← show (∑ i ∈ range n, (rising i).comp (X - 1)) =
          (∑ i ∈ range n, rising i).comp (X - 1) from
        (map_sum (compRingHom (X - 1)) (fun i => rising i) (range n)).symm]
      rw [mul_sum]
      simp_rw [rising_succ]
      rw [Finset.sum_range_succ', show rising 0 = 1 by simp [rising], mul_add, mul_one]
      abel

/- proof_shape: definition
   consumer/obligation: iteratedRow_coeff, rowSum
   prerequisites: production
   direct frozen dependencies: none
   escape_witness: generated array defined by right multiplication of its coefficient rows -/
/-- Barry's generated array, starting from the unit row and multiplying on the right. -/
noncomputable def generatedRow : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ i ∈ range (n + 1), generatedRow n i * production i k

/- proof_shape: content
   consumer/obligation: rowSum_eq_iteratedRow
   prerequisites: iteratedRow_zero_coeff, iteratedRow_succ_coeff
   direct frozen dependencies: none
   escape_witness: equality between independently defined recursions, for every column -/
private theorem iteratedRow_coeff (n k : ℕ) :
    (iteratedRow n).coeff k = generatedRow n k := by
  induction n generalizing k with
  | zero => exact iteratedRow_zero_coeff k
  | succ n ih =>
      rw [iteratedRow_succ_coeff, generatedRow]
      simp only [ih]

/- proof_shape: definition
   consumer/obligation: rowSum_eq_iteratedRow, conjecture27
   prerequisites: rowPolynomial, generatedRow
   direct frozen dependencies: none
   escape_witness: polynomial of the source-generated row -/
/-- The polynomial of row `n` in the array generated by Barry's production matrix. -/
noncomputable def rowSum (n : ℕ) : Polynomial ℤ :=
  rowPolynomial (fun k : Fin (n + 1) => generatedRow n k.val)

/- proof_shape: content
   consumer/obligation: conjecture27
   prerequisites: rowPolynomial_coeff, iteratedRow_coeff, iteratedRow_degree
   direct frozen dependencies: none
   escape_witness: reconstruct the source-generated row as the polynomial iterate -/
private theorem rowSum_eq_iteratedRow (n : ℕ) : rowSum n = iteratedRow n := by
  ext k
  rw [rowSum, rowPolynomial_coeff]
  split
  · exact (iteratedRow_coeff n k).symm
  · exact (coeff_eq_zero_of_natDegree_lt ((iteratedRow_degree n).trans_lt (by omega))).symm

/- proof_shape: content
   consumer/obligation: published Conjecture 27 conclusion (admission basis)
   prerequisites: rowSum_eq_iteratedRow, iteratedRow_ascPochhammer, rising_eq_product
   direct frozen dependencies: none
   escape_witness: all-n rising-product formula for the array defined by right multiplication -/
/-- Conjecture 27 of arXiv:2108.13537v1, with rising products and the empty sum at zero. -/
theorem conjecture27 (n : ℕ) :
    rowSum n = 1 + (1 - X) * ∑ i ∈ range n, ∏ j ∈ range i, (1 - X + C (j : ℤ)) := by
  rw [rowSum_eq_iteratedRow]
  simpa only [rising_eq_product] using iteratedRow_ascPochhammer n

end D5.S1.Recurrence.Algebraic.BarryConjecture27
