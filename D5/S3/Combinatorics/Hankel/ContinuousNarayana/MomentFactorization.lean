/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization
   generality: G
   mirror-B: none
   mirror-E: none(waiver:symbolic-hankel-cauchy-binet-factorization)
   anchors: [D5/S3/Quantum/Schatten/CompoundMatrices]
   utility: none
   digest: Weighted Jacobi powers and exact Cauchy–Binet contraction for Narayana Hankel minors. -/

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Embedding
import D5.S3.Quantum.Schatten.CompoundMatrices

/-!
# Hankel factorization of the continuous Narayana moments

The finite Jacobi matrix is the one in Zeng, arXiv:2610.19548v3, equations (3.3) and
(3.5). The factorization works for arbitrary real edge weights, including zero.
-/

open scoped BigOperators Matrix Polynomial

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

noncomputable section

/-- Zeng's Jacobi coefficients, indexed by the upper endpoint of an edge. -/
def narayanaRho (θ : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then 2 / (1 + θ)
  else (h : ℝ) * ((h : ℝ) + 2 * θ - 1) / (((h : ℝ) + θ - 1) * ((h : ℝ) + θ))

/-- The edge weights after deleting the first `r` rows and columns. -/
def narayanaTailWeights (θ : ℝ) (r : ℕ) (h : ℕ) : ℝ :=
  narayanaRho θ (r + h)

/-- The Jacobi matrix on vertices `0,…,n-1`. The weight `b h` belongs to edge
`{h-1,h}`. -/
def jacobiMatrix (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  Matrix.of fun i j =>
    if i.val = j.val then 1 + Polynomial.X
    else if j.val = i.val + 1 then 1
    else if i.val = j.val + 1 then Polynomial.X * Polynomial.C (b i.val)
    else 0

/-- The product of the lower entries along edges from zero to height `h`. -/
def heightWeight (b : ℕ → ℝ) (h : ℕ) : ℝ[X] :=
  ∏ a ∈ Finset.range h, Polynomial.X * Polynomial.C (b (a + 1))

@[simp] lemma heightWeight_zero (b : ℕ → ℝ) : heightWeight b 0 = 1 := by
  simp [heightWeight]

lemma heightWeight_succ (b : ℕ → ℝ) (h : ℕ) :
    heightWeight b (h + 1) =
      heightWeight b h * (Polynomial.X * Polynomial.C (b (h + 1))) := by
  exact Finset.prod_range_succ _ _

/-- The height weight contributes degree `h` and the product of the scalar edge weights. -/
theorem heightWeight_eq_C_mul_X_pow (b : ℕ → ℝ) (h : ℕ) :
    heightWeight b h =
      Polynomial.C (∏ a ∈ Finset.range h, b (a + 1)) * Polynomial.X ^ h := by
  rw [heightWeight, Finset.prod_mul_distrib, ← map_prod]
  simp [mul_comm]

private lemma jacobiMatrix_eq_zero_of_gap (b : ℕ → ℝ) {n : ℕ} (i j : Fin n)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : jacobiMatrix b n i j = 0 := by
  have h₀ : i.val ≠ j.val := by omega
  have h₁ : j.val ≠ i.val + 1 := by omega
  have h₂ : i.val ≠ j.val + 1 := by omega
  simp [jacobiMatrix, h₀, h₁, h₂]

/-- A matrix power can rise by at most one vertex per step. -/
lemma jacobiMatrix_pow_apply_eq_zero (b : ℕ → ℝ) {n : ℕ} (p : ℕ) (i j : Fin n)
    (h : i.val + p < j.val) : (jacobiMatrix b n ^ p) i j = 0 := by
  induction p generalizing j with
  | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro hij
      subst j
      omega
  | succ p ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : i.val + p < a.val
      · rw [ih a ha, zero_mul]
      · rw [jacobiMatrix_eq_zero_of_gap b a j (Or.inl (by omega)), mul_zero]

/-- A walk from `i` to `j` that reaches the deleted vertices takes at least
`2*n-i-j` steps. Entries below that length are independent of the truncation. -/
theorem jacobiMatrix_pow_castLE (b : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N)
    (p : ℕ) (i j : Fin n) (h : i.val + j.val + p < 2 * n) :
    (jacobiMatrix b N ^ p) (Fin.castLE hn i) (Fin.castLE hn j) =
      (jacobiMatrix b n ^ p) i j := by
  induction p generalizing j with
  | zero =>
      simp [Matrix.one_apply, (Fin.castLE_injective hn).eq_iff]
  | succ p ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      let emb := Fin.castLEEmb hn
      let term := fun a : Fin N =>
        (jacobiMatrix b N ^ p) (Fin.castLE hn i) a *
          jacobiMatrix b N a (Fin.castLE hn j)
      change ∑ a, term a = _
      calc
        (∑ a, term a) = ∑ a ∈ Finset.univ.map emb, term a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          have hna : n ≤ a.val := by
            by_contra! hlt
            exact ha (Finset.mem_map.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          by_cases hj : j.val + 1 < a.val
          · dsimp only [term]
            rw [jacobiMatrix_eq_zero_of_gap b a (Fin.castLE hn j) (Or.inr hj), mul_zero]
          · have hj' := j.isLt
            have hi : i.val + p < a.val := by omega
            dsimp only [term]
            rw [jacobiMatrix_pow_apply_eq_zero b p (Fin.castLE hn i) a hi, zero_mul]
        _ = ∑ a : Fin n, (jacobiMatrix b n ^ p) i a * jacobiMatrix b n a j := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro a _
          change (jacobiMatrix b N ^ p) (Fin.castLE hn i) (Fin.castLE hn a) *
            jacobiMatrix b n a j = _
          by_cases ha : a.val ≤ j.val + 1
          · rw [ih a (by omega)]
          · rw [jacobiMatrix_eq_zero_of_gap b a j (Or.inr (by omega)), mul_zero, mul_zero]

/-- The Jacobi moment needs only vertices `0,…,⌊p/2⌋`. -/
def hankelMoment (b : ℕ → ℝ) (p : ℕ) : ℝ[X] :=
  (jacobiMatrix b (p / 2 + 1) ^ p) 0 0

/-- The finite `(0,0)` moment agrees in every truncation containing
vertices `0,…,⌊p/2⌋`. -/
theorem jacobiMatrix_pow_zero_zero (b : ℕ → ℝ) (p N : ℕ) (h : p / 2 ≤ N) :
    (jacobiMatrix b (N + 1) ^ p) 0 0 = hankelMoment b p := by
  have hpow := jacobiMatrix_pow_castLE b (Nat.succ_le_succ h) p 0 0 (by simp; omega)
  exact hpow

private lemma jacobiMatrix_mul_weights (b : ℕ → ℝ) (n : ℕ) :
    jacobiMatrix b n * Matrix.diagonal (fun i : Fin n => heightWeight b i.val) =
      Matrix.diagonal (fun i : Fin n => heightWeight b i.val) * (jacobiMatrix b n)ᵀ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  by_cases h₀ : i.val = j.val
  · obtain rfl : i = j := Fin.ext h₀
    exact mul_comm _ _
  · by_cases h₁ : j.val = i.val + 1
    · have h₂ : i.val ≠ j.val + 1 := by omega
      simp only [jacobiMatrix, Matrix.of_apply, ite_eq_right h₀, ite_eq_right (Ne.symm h₀),
        ite_eq_left h₁, ite_eq_right h₂, one_mul]
      rw [h₁, heightWeight_succ]
    · by_cases h₂ : i.val = j.val + 1
      · simp only [jacobiMatrix, Matrix.of_apply, ite_eq_right h₀, ite_eq_right (Ne.symm h₀),
          ite_eq_right h₁, ite_eq_left h₂, mul_one]
        rw [h₂, heightWeight_succ, mul_comm]
      · simp only [jacobiMatrix, Matrix.of_apply, ite_eq_right h₀, ite_eq_right (Ne.symm h₀),
          ite_eq_right h₁, ite_eq_right h₂, zero_mul, mul_zero]

/-- Weighted transposition of every Jacobi power, as a matrix identity. -/
theorem jacobiMatrix_pow_mul_weights (b : ℕ → ℝ) (n p : ℕ) :
    jacobiMatrix b n ^ p * Matrix.diagonal (fun i : Fin n => heightWeight b i.val) =
      Matrix.diagonal (fun i : Fin n => heightWeight b i.val) * (jacobiMatrix b n ^ p)ᵀ := by
  induction p with
  | zero => simp
  | succ p ih =>
      simp only [Matrix.transpose_pow] at ih ⊢
      rw [pow_succ, mul_assoc, jacobiMatrix_mul_weights, ← mul_assoc, ih, mul_assoc, pow_succ]

/-- The reversed output entry is the forward entry times its height weight. -/
theorem jacobiMatrix_pow_to_zero (b : ℕ → ℝ) (n p : ℕ) (j : Fin (n + 1)) :
    (jacobiMatrix b (n + 1) ^ p) j 0 =
      heightWeight b j.val * (jacobiMatrix b (n + 1) ^ p) 0 j := by
  have he := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] => A j 0)
    (jacobiMatrix_pow_mul_weights b (n + 1) p)
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Fin.val_zero, heightWeight_zero, mul_one] using he

/-- The first `n+1` output rows on vertices `0,…,n`. -/
def outputMatrix (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  Matrix.of fun i j => (jacobiMatrix b (n + 1) ^ i.val) 0 j

/-- The moment matrix on zero-based row and column indices `0,…,n`. -/
def hankelMatrix (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  Matrix.of fun i j => hankelMoment b (i.val + j.val)

/-- The moment matrix is the output matrix times the height diagonal and the
transposed output matrix. -/
theorem hankelMatrix_factorization (b : ℕ → ℝ) (n : ℕ) :
    hankelMatrix b n = outputMatrix b n *
      Matrix.diagonal (fun j : Fin (n + 1) => heightWeight b j.val) * (outputMatrix b n)ᵀ := by
  apply Matrix.ext
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  change hankelMoment b (i.val + j.val) = _
  rw [← jacobiMatrix_pow_zero_zero b (i.val + j.val) n (by omega), pow_add]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, outputMatrix,
    Matrix.of_apply, jacobiMatrix_pow_to_zero, mul_assoc]

/-- Cauchy–Binet contraction for arbitrary embedded row and column tuples.
Each intermediate subset is enumerated in increasing order. -/
theorem hankelMinor_cauchyBinet (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)) :
    ((hankelMatrix b n).submatrix rows cols).det =
      ∑ S : {S : Finset (Fin (n + 1)) // S.card = k},
        (∏ a : Fin k, heightWeight b (S.1.orderEmbOfFin S.2 a).val) *
          ((outputMatrix b n).submatrix rows (S.1.orderEmbOfFin S.2)).det *
          ((outputMatrix b n).submatrix cols (S.1.orderEmbOfFin S.2)).det := by
  rw [hankelMatrix_factorization, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  let e := S.1.orderEmbOfFin S.2
  change (((outputMatrix b n * Matrix.diagonal (fun j : Fin (n + 1) =>
      heightWeight b j.val)).submatrix rows e).det *
        (((outputMatrix b n)ᵀ).submatrix e cols).det) = _
  have hleft : (outputMatrix b n * Matrix.diagonal (fun j : Fin (n + 1) =>
      heightWeight b j.val)).submatrix rows e =
      Matrix.of (fun i j => heightWeight b (e j).val *
        ((outputMatrix b n).submatrix rows e) i j) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_diagonal, mul_comm]
  have hright : ((outputMatrix b n)ᵀ).submatrix e cols =
      ((outputMatrix b n).submatrix cols e)ᵀ := rfl
  rw [hleft, Matrix.det_mul_row, hright, Matrix.det_transpose]

/-- An output minor vanishes if it includes a height above every selected row. -/
theorem outputMinor_eq_zero_of_above (b : ℕ → ℝ) {n k : ℕ}
    (rows heights : Fin k → Fin (n + 1)) (a : Fin k)
    (habove : ∀ i, (rows i).val < (heights a).val) :
    ((outputMatrix b n).submatrix rows heights).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero a
  intro i
  exact jacobiMatrix_pow_apply_eq_zero b (rows i).val 0 (heights a) (by simpa using habove i)

/-- The contraction can be restricted to heights bounded by both index tuples. -/
theorem hankelMinor_cauchyBinet_of_bounds (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)) (rowBound colBound : ℕ)
    (hrows : ∀ i, (rows i).val ≤ rowBound) (hcols : ∀ j, (cols j).val ≤ colBound) :
    ((hankelMatrix b n).submatrix rows cols).det =
      ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin (n + 1)) // S.card = k} =>
        ∀ a : Fin k, (S.1.orderEmbOfFin S.2 a).val ≤ min rowBound colBound),
        (∏ a : Fin k, heightWeight b (S.1.orderEmbOfFin S.2 a).val) *
          ((outputMatrix b n).submatrix rows (S.1.orderEmbOfFin S.2)).det *
          ((outputMatrix b n).submatrix cols (S.1.orderEmbOfFin S.2)).det := by
  rw [hankelMinor_cauchyBinet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  let e := S.1.orderEmbOfFin S.2
  by_cases h : ∀ a : Fin k, (e a).val ≤ min rowBound colBound
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ := not_forall.mp h
    by_cases hr : rowBound < (e a).val
    · rw [outputMinor_eq_zero_of_above b rows e a
        (fun i => (hrows i).trans_lt hr), mul_zero, zero_mul]
    · have hc : colBound < (e a).val := by
        by_contra! hc
        exact ha (le_min (Nat.le_of_not_gt hr) hc)
      rw [outputMinor_eq_zero_of_above b cols e a
        (fun j => (hcols j).trans_lt hc), mul_zero]

/-- Coefficients of the Hankel minor after contracting the heights. A subset contributes
only in degrees at least the sum of its heights. -/
theorem coeff_hankelMinor_cauchyBinet (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)) (d : ℕ) :
    (((hankelMatrix b n).submatrix rows cols).det).coeff d =
      ∑ S : {S : Finset (Fin (n + 1)) // S.card = k},
        let e := S.1.orderEmbOfFin S.2
        let degree := ∑ a : Fin k, (e a).val
        if degree ≤ d then
          (∏ a : Fin k, ∏ h ∈ Finset.range (e a).val, b (h + 1)) *
            (((outputMatrix b n).submatrix rows e).det *
              ((outputMatrix b n).submatrix cols e).det).coeff (d - degree)
        else 0 := by
  rw [hankelMinor_cauchyBinet, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  simp only [heightWeight_eq_C_mul_X_pow, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp_all


end

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
