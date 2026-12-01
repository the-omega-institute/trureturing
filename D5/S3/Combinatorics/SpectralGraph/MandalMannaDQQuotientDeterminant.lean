/- GID: D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The C-graph signless distance quotient determinant reduces to weighted path matchings. -/

import D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# The C-graph distance signless Laplacian quotient determinant

Mandal and Manna, arXiv:2610.08599v1, Theorem 4.3 and §4.4,
give the quotient and leave its determinant expansion open.
The determinant clause of Open Problem 14.6 in arXiv:2611.06981v1
is solved by column scaling, adjacent differences, and the weighted
matching expansion for the resulting tridiagonal matrix.
The proof uses the existing generic `det_sparse_front` and `Adm` results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Polynomial
open scoped BigOperators Matrix

namespace D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant

section Reduction

variable {R : Type*} [CommRing R]

/-- The column-normalized symmetric matrix from Theorem 4.3. -/
def dense (n : ℕ) (b r : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i = j then b i.val else -r (max i.val j.val)

/-- Adjacent row differences, leaving the last row untouched. -/
def adjacentDifference (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (if i = j then 1 else 0) - (if i.val + 1 = j.val then 1 else 0)

private theorem adjacentDifference_det (n : ℕ) :
    (adjacentDifference (R := R) n).det = 1 := by
  have h : (adjacentDifference (R := R) n).IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    simp [adjacentDifference, Fin.ext_iff, show i.val ≠ j.val by omega,
      show i.val + 1 ≠ j.val by omega]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [adjacentDifference]

private theorem sum_next {n : ℕ} (f : Fin n → R) (i : Fin n) :
    (∑ k : Fin n, if i.val + 1 = k.val then f k else 0) =
      if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · simp
    · intro k _ hk
      apply ite_eq_right
      intro he
      apply hk
      exact Fin.ext he.symm
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro k _
    apply ite_eq_right
    omega

private theorem adjacent_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    (adjacentDifference (R := R) n * A) i j =
      A i j - (if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0) := by
  rw [Matrix.mul_apply]
  simp only [adjacentDifference, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_next]

private theorem mul_adjacent_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    (A * (adjacentDifference (R := R) n)ᵀ) i j =
      A i j - (if h : j.val + 1 < n then A i ⟨j.val + 1, h⟩ else 0) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, adjacentDifference, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_next]

/-- The diagonal after taking adjacent differences. The last entry is exceptional. -/
def diagonalWeight (n : ℕ) (b r : ℕ → R) (i : ℕ) : R :=
  if i + 1 < n then b i + b (i + 1) + 2 * r (i + 1) else b i

/-- The off-diagonal entry between vertices i and i+1. -/
def edgeWeight (b r : ℕ → R) (i : ℕ) : R := -b (i + 1) - r (i + 1)

/-- A symmetric tridiagonal matrix with arbitrary diagonal and off-diagonal weights. -/
def tridiagonal (n : ℕ) (d s : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i = j then d i.val
    else if i.val + 1 = j.val then s i.val
    else if j.val + 1 = i.val then s j.val else 0

private theorem congruence_eq_tridiagonal (n : ℕ) (b r : ℕ → R) :
    adjacentDifference n * dense n b r * (adjacentDifference n)ᵀ =
      tridiagonal n (diagonalWeight n b r) (edgeWeight b r) := by
  ext i j
  rw [mul_adjacent_transpose, adjacent_mul]
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  all_goals simp only [hi, hj, dite_true, dite_false, adjacent_mul, dense, diagonalWeight,
    edgeWeight, tridiagonal, Fin.ext_iff]
  all_goals split_ifs <;> try omega
  all_goals
    try simp only [max_def]
    try split_ifs
    all_goals try contradiction
    all_goals try omega
  all_goals
    first
    | have h : i.val = j.val := by omega
      rw [h]
      ring
    | have h : i.val + 1 = j.val := by omega
      rw [← h]
      ring
    | have h : j.val + 1 = i.val := by omega
      rw [← h]
      ring
    | ring

/-- Adjacent differences preserve the normalized determinant. -/
theorem dense_det_eq_tridiagonal (n : ℕ) (b r : ℕ → R) :
    (dense n b r).det = (tridiagonal n (diagonalWeight n b r) (edgeWeight b r)).det := by
  rw [← congruence_eq_tridiagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, adjacentDifference_det, one_mul, mul_one]

end Reduction

section Matching

open D5.S1.Words.AdmissibleWords.AdmissibleCount
open D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant (det_sparse_front)

variable {R : Type*} [CommRing R]

/-- Reverse vertex order turns expansion at the first row into a prefix recurrence. -/
private def reversedTridiagonal (n : ℕ) (d s : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  (tridiagonal n d s).submatrix Fin.revPerm Fin.revPerm

private theorem reversed_apply (n : ℕ) (d s : ℕ → R) (i j : Fin n) :
    reversedTridiagonal n d s i j =
      if i = j then d (n - 1 - i.val)
      else if i.val + 1 = j.val then s (n - 1 - j.val)
      else if j.val + 1 = i.val then s (n - 1 - i.val) else 0 := by
  simp only [reversedTridiagonal, Matrix.submatrix_apply, tridiagonal,
    Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs
  all_goals try omega
  all_goals first | rfl | (congr 1; omega)

/-- The tridiagonal determinant recurrence in the original chronological order. -/
theorem tridiagonal_det_step (n : ℕ) (d s : ℕ → R) :
    (tridiagonal (n + 2) d s).det =
      d (n + 1) * (tridiagonal (n + 1) d s).det -
        s n ^ 2 * (tridiagonal n d s).det := by
  let A := reversedTridiagonal (n + 2) d s
  have hA : A.det = (tridiagonal (n + 2) d s).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm _
  rw [← hA, det_sparse_front A]
  · have ht : A.submatrix Fin.succ Fin.succ = reversedTridiagonal (n + 1) d s := by
      ext i j : 1
      simp only [A, Matrix.submatrix_apply, reversed_apply, Fin.succ_inj,
        Fin.val_succ]
      split_ifs
      all_goals try omega
      all_goals first | rfl | (congr 1; omega)
    have ht2 : A.submatrix (fun i : Fin n => i.succ.succ)
        (fun j : Fin n => j.succ.succ) = reversedTridiagonal n d s := by
      ext i j : 1
      simp only [A, Matrix.submatrix_apply, reversed_apply, Fin.succ_inj,
        Fin.val_succ]
      split_ifs
      all_goals try omega
      all_goals first | rfl | (congr 1; omega)
    rw [ht, ht2]
    unfold reversedTridiagonal
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]
    simp [A, reversed_apply, pow_two]
  · intro j
    simp [A, reversed_apply, Fin.ext_iff, Fin.val_succ]
  · intro i
    simp [A, reversed_apply, Fin.ext_iff, Fin.val_succ]

/-- A bit at reverse vertex i selects the edge joining it to the next reverse vertex.
The final bit is forced to false, and adjacent true bits are disallowed. Thus these
words are precisely the matchings of the path with n vertices. -/
def lastFalse {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ i : Fin n, i.val + 1 = n → w i = false

def pathMatching {n : ℕ} (w : Fin n → Bool) : Prop :=
  Adm n w ∧ lastFalse w

private theorem lastFalse_cons {n : ℕ} (a : Bool) (w : Fin n → Bool) :
    lastFalse (Fin.cons a w) ↔ (n = 0 → a = false) ∧ lastFalse w := by
  constructor
  · intro h
    constructor
    · intro hn
      have h0 := h 0 (by simp [hn])
      simpa using h0
    · intro i hi
      have h1 := h i.succ (by simp; omega)
      simpa using h1
  · rintro ⟨ha, hw⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      simp only [Fin.cons_zero]
      apply ha
      simp at hi
      omega
    · intro hi
      simp only [Fin.cons_succ]
      apply hw
      simp at hi
      omega

private theorem matching_cons_false {n : ℕ} (w : Fin n → Bool) :
    pathMatching (Fin.cons false w) ↔ pathMatching w := by
  simp [pathMatching, adm_cons_false, lastFalse_cons]

private theorem matching_cons_true_false {n : ℕ} (w : Fin n → Bool) :
    pathMatching (Fin.cons true (Fin.cons false w)) ↔ pathMatching w := by
  simp [pathMatching, adm_two_iff, adm_cons_false, lastFalse_cons]

private theorem matching_not_true_true {n : ℕ} (w : Fin n → Bool) :
    ¬ pathMatching (Fin.cons true (Fin.cons true w)) := by
  simp [pathMatching, adm_two_iff]

/-- Exact validity criterion for the Boolean representation of a path matching. -/
theorem pathMatching_iff {n : ℕ} (w : Fin n → Bool) :
    pathMatching w ↔
      (∀ i : Fin n, w i = true → i.val + 1 < n) ∧
      (∀ i j : Fin n, i.val + 1 = j.val → w i = false ∨ w j = false) := by
  rw [pathMatching, adm_iff_no_adjacent_true]
  constructor
  · rintro ⟨ha, hl⟩
    refine ⟨?_, ha⟩
    intro i hi
    by_contra! hn
    have h := hl i (by omega)
    simp_all
  · rintro ⟨hl, ha⟩
    refine ⟨ha, ?_⟩
    intro i hi
    cases h : w i
    · rfl
    · have := hl i h
      omega

/-- The preceding edge bit in reverse vertex order, with a boundary value p. -/
def previousBit {n : ℕ} (p : Bool) (w : Fin n → Bool) (i : Fin n) : Bool :=
  if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else p

private theorem previousBit_cons_zero {n : ℕ} (p a : Bool) (w : Fin n → Bool) :
    previousBit p (Fin.cons a w) 0 = p := by
  simp [previousBit]

private theorem previousBit_cons_succ {n : ℕ} (p a : Bool)
    (w : Fin n → Bool) (i : Fin n) :
    previousBit p (Fin.cons a w) i.succ = previousBit a w i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [previousBit]
    · simp [previousBit]
      exact Fin.cons_succ (α := fun _ : Fin (n + 2) => Bool) a w j.castSucc

/-- Product of the weights -s² on selected edges. The sentinel bit has weight one
for every valid matching. -/
def matchingEdgeProduct {n : ℕ} (s : ℕ → R) (w : Fin n → Bool) : R :=
  ∏ i : Fin n, if w i then -(s (n - 2 - i.val)) ^ 2 else 1

/-- Product of the diagonal weights at uncovered vertices. -/
def matchingVertexProduct {n : ℕ} (p : Bool) (d : ℕ → R)
    (w : Fin n → Bool) : R :=
  ∏ i : Fin n, if w i || previousBit p w i then 1 else d (n - 1 - i.val)

/-- Product of -s² for selected edges and d for uncovered vertices. -/
def matchingWeight {n : ℕ} (d s : ℕ → R) (w : Fin n → Bool) : R :=
  matchingEdgeProduct s w * matchingVertexProduct false d w

private theorem matchingEdgeProduct_cons {n : ℕ} (s : ℕ → R) (a : Bool)
    (w : Fin n → Bool) :
    matchingEdgeProduct s (Fin.cons a w) =
      (if a then -(s (n - 1)) ^ 2 else 1) * matchingEdgeProduct s w := by
  rw [matchingEdgeProduct, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, matchingEdgeProduct]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.cons_succ, Fin.val_succ]
  rw [show n + 1 - 2 - (i.val + 1) = n - 2 - i.val by omega]

private theorem matchingVertexProduct_cons {n : ℕ} (d : ℕ → R) (p a : Bool)
    (w : Fin n → Bool) :
    matchingVertexProduct p d (Fin.cons a w) =
      (if a || p then 1 else d n) * matchingVertexProduct a d w := by
  rw [matchingVertexProduct, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, previousBit_cons_zero, Fin.val_zero, Nat.sub_zero,
    Nat.add_sub_cancel, matchingVertexProduct]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.cons_succ, previousBit_cons_succ, Fin.val_succ]
  congr 2
  omega

private theorem matchingWeight_cons_false {n : ℕ} (d s : ℕ → R)
    (w : Fin n → Bool) :
    matchingWeight d s (Fin.cons false w) = d n * matchingWeight d s w := by
  simp [matchingWeight, matchingEdgeProduct_cons, matchingVertexProduct_cons]
  ring

private theorem matchingWeight_cons_true_false {n : ℕ} (d s : ℕ → R)
    (w : Fin n → Bool) :
    matchingWeight d s (Fin.cons true (Fin.cons false w)) =
      -(s n ^ 2) * matchingWeight d s w := by
  simp [matchingWeight, matchingEdgeProduct_cons, matchingVertexProduct_cons]
  ring

/-- The explicit path-matching sum. Zero terms exclude precisely the invalid words. -/
noncomputable def matchingSum (n : ℕ) (d s : ℕ → R) : R := by
  classical
  exact ∑ w ∈ (Finset.univ.filter (pathMatching (n := n))), matchingWeight d s w

/-- The products can equivalently be restricted to just selected edges and uncovered
vertices. Indices of the weights are in chronological order. -/
theorem matchingWeight_eq_products {n : ℕ} (d s : ℕ → R) (w : Fin n → Bool) :
    matchingWeight d s w =
      (∏ i ∈ (Finset.univ.filter (fun i : Fin n => w i = true)),
        -(s (n - 2 - i.val)) ^ 2) *
      (∏ i ∈ (Finset.univ.filter (fun i : Fin n =>
        w i = false ∧ previousBit false w i = false)), d (n - 1 - i.val)) := by
  unfold matchingWeight matchingEdgeProduct matchingVertexProduct
  simp only [Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases w i <;> cases previousBit false w i <;> simp

private theorem sum_bool_vectors {n : ℕ} (f : (Fin (n + 1) → Bool) → R) :
    ∑ w, f w = (∑ w : Fin n → Bool, f (Fin.cons false w)) +
      ∑ w : Fin n → Bool, f (Fin.cons true w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
  simp [Fintype.sum_prod_type, Fin.consEquiv, add_comm]

theorem matchingSum_zero (d s : ℕ → R) : matchingSum 0 d s = 1 := by
  classical
  unfold matchingSum
  simp only [Finset.sum_filter]
  simp [pathMatching, Adm, lastFalse, matchingWeight,
    matchingEdgeProduct, matchingVertexProduct]

theorem matchingSum_one (d s : ℕ → R) : matchingSum 1 d s = d 0 := by
  classical
  unfold matchingSum
  simp only [Finset.sum_filter]
  rw [sum_bool_vectors]
  simp [pathMatching, Adm, lastFalse, matchingWeight, matchingEdgeProduct,
    matchingVertexProduct, previousBit]

/-- The two disjoint cases at the final vertex: uncovered or joined to its predecessor. -/
theorem matchingSum_step (n : ℕ) (d s : ℕ → R) :
    matchingSum (n + 2) d s = d (n + 1) * matchingSum (n + 1) d s -
      s n ^ 2 * matchingSum n d s := by
  classical
  unfold matchingSum
  simp only [Finset.sum_filter]
  rw [sum_bool_vectors]
  rw [sum_bool_vectors (f := fun w : Fin (n + 1) → Bool =>
    if pathMatching (Fin.cons true w) then matchingWeight d s (Fin.cons true w) else 0)]
  simp only [matching_cons_false, matching_cons_true_false, matching_not_true_true,
    matchingWeight_cons_false, matchingWeight_cons_true_false, ite_false,
    Finset.sum_const_zero, add_zero, sub_eq_add_neg, ← neg_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> split_ifs <;> simp

/-- The determinant equals the literal weighted path-matching sum in every order. -/
theorem tridiagonal_det_eq_matchingSum (n : ℕ) (d s : ℕ → R) :
    (tridiagonal n d s).det = matchingSum n d s := by
  induction n using Nat.twoStepInduction with
  | zero => simp [matchingSum_zero]
  | one => simp [tridiagonal, matchingSum_one]
  | more n ih ih1 => rw [tridiagonal_det_step, matchingSum_step, ih, ih1]

/-- The ordinary continuant recurrence on the chronological prefixes. -/
def continuant (d s : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => d 0
  | n+2 => d (n + 1) * continuant d s (n + 1) - s n ^ 2 * continuant d s n

theorem matchingSum_eq_continuant (n : ℕ) (d s : ℕ → R) :
    matchingSum n d s = continuant d s n := by
  induction n using Nat.twoStepInduction with
  | zero => exact matchingSum_zero _ _
  | one => exact matchingSum_one _ _
  | more n ih ih1 => rw [matchingSum_step, continuant, ih, ih1]

end Matching

section Source

/-- The source's within-block distance, in zero-based indexing. -/
def c (i : ℕ) : ℚ := if i % 2 = 0 then 1 else 2

/-- The distance between two distinct blocks is r(max i j). -/
def r (i : ℕ) : ℚ := 3 - c i

/-- The transmission from the source's constant distances between blocks. -/
def transmission (n : ℕ) (α : ℕ → ℕ) (i : ℕ) : ℚ :=
  ((α i : ℚ) - 1) * c i +
    ∑ j ∈ Finset.range n, if i = j then 0 else (α j : ℚ) * r (max i j)

/-- The literal quotient in Mandal and Manna, Theorem 4.3 (arXiv:2610.08599v1). -/
noncomputable def quotient (n : ℕ) (α : ℕ → ℕ) (T : ℕ → ℚ) :
    Matrix (Fin n) (Fin n) ℚ[X] :=
  fun i j => C (if i = j then T i.val + ((α i.val : ℚ) - 1) * c i.val
    else (α j.val : ℚ) * r (max i.val j.val))

/-- Column-normalized diagonal b, with rational inverse encoded as a constant polynomial. -/
noncomputable def normalizedDiagonal (α : ℕ → ℕ) (T : ℕ → ℚ) (i : ℕ) : ℚ[X] :=
  (X - C (T i) + C (c i)) * C ((α i : ℚ)⁻¹) - C (c i)

private theorem columnScaling (n : ℕ) (α : ℕ → ℕ) (T : ℕ → ℚ)
    (hα : ∀ i < n, 0 < α i) :
    (X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - quotient n α T =
      dense n (normalizedDiagonal α T) (fun i => C (r i)) *
        Matrix.diagonal (fun j : Fin n => C (α j.val : ℚ)) := by
  ext i j : 1
  rw [Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst j
    have hne : (α i.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hα i.val i.isLt))
    have hinv : C ((α i.val : ℚ)⁻¹) * C (α i.val : ℚ) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hne, C_1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
      smul_eq_mul, mul_one, quotient, dense, normalizedDiagonal, C_add, C_mul, C_sub, C_1]
    simp only [sub_mul, mul_assoc, hinv, mul_one, one_mul]
    ring
  · simp [Matrix.sub_apply, Matrix.smul_apply, quotient, dense, hij, C_mul, mul_comm]

/-- The determinant of xI-Q is the block-size product times the tridiagonal determinant. -/
theorem quotient_det_reduction (n : ℕ) (α : ℕ → ℕ) (T : ℕ → ℚ)
    (hα : ∀ i < n, 0 < α i) :
    ((X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - quotient n α T).det =
      (∏ i : Fin n, C (α i.val : ℚ)) *
        (tridiagonal n
          (diagonalWeight n (normalizedDiagonal α T) (fun i => C (r i)))
          (edgeWeight (normalizedDiagonal α T) (fun i => C (r i)))).det := by
  rw [columnScaling n α T hα, Matrix.det_mul, Matrix.det_diagonal,
    dense_det_eq_tridiagonal, mul_comm]

/-- The coefficient identity holds even with arbitrary transmissions, in particular
for those in Theorem 4.3. Its weights and determinant all lie in ℚ[X]. -/
theorem quotient_det_matching (n : ℕ) (α : ℕ → ℕ) (T : ℕ → ℚ)
    (hα : ∀ i < n, 0 < α i) :
    let b := normalizedDiagonal α T
    let d := diagonalWeight n b (fun i => C (r i))
    let s := edgeWeight b (fun i => C (r i))
    ((X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - quotient n α T).det =
      (∏ i : Fin n, C (α i.val : ℚ)) * matchingSum n d s ∧
    matchingSum n d s = continuant d s n := by
  dsimp only
  constructor
  · rw [quotient_det_reduction n α T hα, tridiagonal_det_eq_matchingSum]
  · exact matchingSum_eq_continuant _ _ _

/-- Extend a finite block-size vector by zero for use in the scalar weight functions.
Only indices less than n are read by the determinant or matching sum. -/
def blockSizes {n : ℕ} (α : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then α ⟨i, h⟩ else 0

@[simp] theorem blockSizes_apply {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    blockSizes α i.val = α i := by
  simp [blockSizes, i.isLt]

/-- The determinant clause of Open Problem 14.6, arXiv:2611.06981v1.
Theorem 4.3 of arXiv:2610.08599v1 supplies the quotient entries, with
transmissions computed from the constant within-block and cross-block
distances. The original source assumes even order n ≥ 2 and positive sizes. -/
theorem result (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
    (α : Fin n → ℕ) (hα : ∀ i, 0 < α i) :
    let a := blockSizes α
    let T := transmission n a
    let b := normalizedDiagonal a T
    let d := diagonalWeight n b (fun i => C (r i))
    let s := edgeWeight b (fun i => C (r i))
    ((X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) - quotient n a T).det =
      (∏ i : Fin n, C (α i : ℚ)) * matchingSum n d s ∧
    matchingSum n d s = continuant d s n := by
  have ha : ∀ i < n, 0 < blockSizes α i := by
    intro i hi
    simpa [blockSizes, hi] using hα ⟨i, hi⟩
  simpa only [blockSizes_apply] using
    quotient_det_matching n (blockSizes α) (transmission n (blockSizes α)) ha

end Source

#print axioms dense_det_eq_tridiagonal
#print axioms quotient_det_reduction
#print axioms pathMatching_iff
#print axioms matchingWeight_eq_products
#print axioms tridiagonal_det_eq_matchingSum
#print axioms matchingSum_eq_continuant
#print axioms result

end D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
