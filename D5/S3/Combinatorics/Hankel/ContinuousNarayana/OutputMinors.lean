/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors
   mirror-E: none(waiver:symbolic-output-minor-identity)
   anchors: []
   utility: none
   digest: Finite Jacobi output matrices factor into shifted bordered matrices, with minors
     given by a sum over chains of subsets. -/

import D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
import Mathlib.Data.List.OfFn

/-! The finite output-matrix step for Zeng, arXiv:2610.19548v3, Proposition 2.4 and §9.
The weights `b h` are arbitrary real numbers. The Jacobi tail is obtained by choosing
`b h = ρ (r + h)` at positive heights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

open Matrix Polynomial
open scoped BigOperators

@[simp] private theorem outputMatrix_apply (b : ℕ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    outputMatrix b n i j = (jacobiMatrix b (n + 1) ^ i.val) 0 j := rfl

private theorem jacobi_pow_castSucc (b : ℕ → ℝ) (n : ℕ) {a : ℕ} (ha : a ≤ n + 1)
    (j : Fin (n + 1)) :
    (jacobiMatrix b (n + 2) ^ a) 0 j.castSucc = (jacobiMatrix b (n + 1) ^ a) 0 j := by
  exact jacobiMatrix_pow_castLE b (Nat.le_succ (n + 1)) a 0 j (by simp; omega)

/-- The entries of `T` start with the row vector at height zero, followed by rows
of the Jacobi matrix in order. -/
def borderedEntry (b : ℕ → ℝ) (i j : ℕ) : ℝ[X] :=
  if i = 0 then (if j = 0 then 1 else 0) else
  if i - 1 = j then 1 + X else
  if j = i then 1 else
  if i - 1 = j + 1 then X * C (b (i - 1)) else 0

/-- The matrix `T_n` has size `n+2` and uses Jacobi rows zero through `n`. -/
def borderedMatrix (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X] :=
  Matrix.of fun i j => borderedEntry b i.val j.val

@[simp] private theorem borderedMatrix_zero (b : ℕ → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    borderedMatrix b n 0 j = if (0 : Fin (n + 2)) = j then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [borderedMatrix, borderedEntry]
  · simp [borderedMatrix, borderedEntry, Ne.symm (Fin.succ_ne_zero j)]

@[simp] private theorem borderedMatrix_succ (b : ℕ → ℝ) (n : ℕ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    borderedMatrix b n i.succ j = jacobiMatrix b (n + 2) i.castSucc j := by
  simp [borderedMatrix, borderedEntry, jacobiMatrix]

/-- Adjoin a single leading identity entry, with zero off-diagonal blocks. -/
def prependIdentity {n : ℕ} : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] →*
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X] where
  toFun A := Matrix.of (Fin.cases (Fin.cases 1 fun _ => 0)
    (fun i => Fin.cases 0 fun j => A i j))
  map_one' := by
    ext1 i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  map_mul' A B := by
    ext1 i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] private theorem prependIdentity_zero_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X]) :
    prependIdentity A 0 0 = 1 := rfl

@[simp] private theorem prependIdentity_zero_succ {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X]) (j : Fin (n + 1)) :
    prependIdentity A 0 j.succ = 0 := rfl

@[simp] private theorem prependIdentity_succ_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X]) (i : Fin (n + 1)) :
    prependIdentity A i.succ 0 = 0 := rfl

@[simp] private theorem prependIdentity_succ_succ {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X]) (i j : Fin (n + 1)) :
    prependIdentity A i.succ j.succ = A i j := rfl

/-- The one-step bordering identity `O_{n+1} = diag(1, O_n) T_n`. -/
theorem outputMatrix_succ (b : ℕ → ℝ) (n : ℕ) :
    outputMatrix b (n + 1) = prependIdentity (outputMatrix b n) * borderedMatrix b n := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [outputMatrix_apply, Fin.val_succ, pow_succ, Matrix.mul_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [prependIdentity_succ_zero, zero_mul, zero_add, prependIdentity_succ_succ,
      outputMatrix_apply, borderedMatrix_succ]
    rw [Fin.sum_univ_castSucc,
      jacobiMatrix_pow_apply_eq_zero b i.val 0 (Fin.last (n + 1)) (by simpa using i.isLt),
      zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [jacobi_pow_castSucc b n (Nat.le_of_lt i.isLt) k]

/-- Factor `p` (zero-based) is `diag(I_{n-(p+1)}, T_p)` on heights zero
through `n`. The mixed blocks are zero. -/
def shiftedBordered (b : ℕ → ℝ) (n : ℕ) (p : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  Matrix.of fun i j =>
    let offset := n - (p.val + 1)
    if i.val < offset then (if i = j then 1 else 0) else
    if j.val < offset then 0 else
    borderedEntry b (i.val - offset) (j.val - offset)

private theorem shiftedBordered_last (b : ℕ → ℝ) (n : ℕ) :
    shiftedBordered b (n + 1) (Fin.last n) = borderedMatrix b n := by
  ext1 i j
  simp [shiftedBordered, borderedMatrix]

private theorem shiftedBordered_castSucc (b : ℕ → ℝ) (n : ℕ) (p : Fin n) :
    shiftedBordered b (n + 1) p.castSucc = prependIdentity (shiftedBordered b n p) := by
  have hoff : n + 1 - (p.val + 1) = (n - (p.val + 1)) + 1 := by
    have := p.isLt
    omega
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [shiftedBordered, hoff]
  · simp [shiftedBordered, hoff, Ne.symm (Fin.succ_ne_zero j)]
  · simp [shiftedBordered, hoff]
  · simp [shiftedBordered, hoff, Nat.succ_sub_succ_eq_sub]

private theorem outputMatrix_zero (b : ℕ → ℝ) : outputMatrix b 0 = 1 := by
  ext1 i j
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp

/-- The ordered product `B₁ ⋯ Bₙ` gives the finite Jacobi output matrix. -/
theorem outputMatrix_eq_prod_shiftedBordered (b : ℕ → ℝ) (n : ℕ) :
    outputMatrix b n = (List.ofFn (shiftedBordered b n)).prod := by
  induction n with
  | zero => simp [outputMatrix_zero]
  | succ n ih =>
    rw [outputMatrix_succ, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp only [shiftedBordered_castSucc, shiftedBordered_last, List.prod_cons, List.prod_nil,
      mul_one]
    rw [List.ofFn_comp' (shiftedBordered b n) (prependIdentity (n := n)), List.prod_hom]

/-- A minor with the given increasing row and column embeddings. -/
def matrixMinor {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ[X])
    (I J : Fin k ↪o Fin d) : ℝ[X] :=
  (A.submatrix I J).det

/-- A choice of `k` intermediate indices, ordered by their natural values. -/
abbrev MinorIndex (d k : ℕ) := {S : Finset (Fin d) // S.card = k}

/-- The increasing embedding associated with an intermediate subset. -/
def MinorIndex.embedding {d k : ℕ} (S : MinorIndex d k) : Fin k ↪o Fin d :=
  S.val.orderEmbOfFin S.property

private theorem matrixMinor_mul {d k : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ[X])
    (I J : Fin k ↪o Fin d) :
    matrixMinor (A * B) I J =
      ∑ S : MinorIndex d k, matrixMinor A I S.embedding * matrixMinor B S.embedding J := by
  have h : (A * B).submatrix I J = A.submatrix I id * B.submatrix id J := by
    ext1 i j
    simp [Matrix.mul_apply]
  unfold matrixMinor
  rw [h, cauchyBinet]
  rfl

/-- The product of factor minors along one chain with fixed endpoints.
A chain for `n+1` factors has `n` intermediate subsets. -/
def chainTerm {d k n : ℕ} (B : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ[X])
    (I J : Fin k ↪o Fin d) (chain : Fin n → MinorIndex d k) : ℝ[X] :=
  ∏ p : Fin (n + 1), matrixMinor (B p)
    (Fin.cons (α := fun _ => Fin k ↪o Fin d) I (fun q => (chain q).embedding) p)
    (Fin.snoc (α := fun _ => Fin k ↪o Fin d) (fun q => (chain q).embedding) J p)

private theorem matrixMinor_prod_eq_chain_sum {d k n : ℕ}
    (B : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ[X]) (I J : Fin k ↪o Fin d) :
    matrixMinor (List.ofFn B).prod I J =
      ∑ chain : Fin n → MinorIndex d k, chainTerm B I J chain := by
  induction n generalizing I with
  | zero =>
    simp [List.ofFn_succ, chainTerm, Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, matrixMinor_mul]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => MinorIndex d k)) _ _ ?_
    rintro ⟨S, chain⟩
    have hchain :
        (fun q => (((Fin.consEquiv (fun _ : Fin (n + 1) => MinorIndex d k)) (S, chain)) q).embedding) =
          Fin.cons S.embedding (fun q => (chain q).embedding) := by
      funext q
      refine Fin.cases ?_ (fun q => ?_) q <;> simp
    conv_rhs =>
      rw [chainTerm, hchain, ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, chainTerm]

/-- At size one there are no factors. Every admissible pair of embeddings
selects the same indices, and its minor has the empty-product value. -/
theorem output_minor_zero (b : ℕ → ℝ) {k : ℕ} (I J : Fin k ↪o Fin 1) :
    matrixMinor (outputMatrix b 0) I J = 1 := by
  have h : I = J := by
    ext i
    exact congrArg Fin.val ((Fin.eq_zero (I i)).trans (Fin.eq_zero (J i)).symm)
  subst J
  rw [outputMatrix_zero, matrixMinor, Matrix.submatrix_one I I.injective, Matrix.det_one]

/-- The exact Cauchy–Binet expansion of a finite output minor. Each intermediate
subset is chosen independently and used in increasing order in both adjacent factors. -/
theorem output_minor_eq_chain_sum (b : ℕ → ℝ) (n k : ℕ)
    (I J : Fin k ↪o Fin (n + 2)) :
    matrixMinor (outputMatrix b (n + 1)) I J =
      ∑ chain : Fin n → MinorIndex (n + 2) k,
        chainTerm (shiftedBordered b (n + 1)) I J chain := by
  rw [outputMatrix_eq_prod_shiftedBordered, matrixMinor_prod_eq_chain_sum]

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
