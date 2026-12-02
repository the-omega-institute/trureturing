/- GID: D5/S3/VertexAlgebra/StateField/C48PrismTransfer
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48PrismTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify both symmetric single-P4 prism traces with the same triangle square sum. -/

module

public import Mathlib.LinearAlgebra.Matrix.Vec

/-! In orthonormal coordinates the weight-three cubic gives the transfer matrix
and the symmetric weight-four matrices give the rung Gram. -/

public section

open Matrix
open scoped Kronecker

namespace D5.S3.VertexAlgebra.StateField.C48PrismTransfer

/-- In column-major coordinates the signed triangle traces are the entries of
the transferred symmetric matrices. The direct and reshuffled prism
contractions both sum the squares of these traces. -/
theorem symmetric_prism_transfer {R n q : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype q] (Ω : n → n → n → R) (S : q → Matrix n n R)
    (hCyclic : ∀ a b c, Ω a b c = Ω b c a)
    (hSkew : ∀ a b c, Ω a b c = -Ω a c b) (hS : ∀ u, (S u)ᵀ = S u) :
    let A : n → Matrix n n R := fun i => of fun a b => Ω i b a
    let K := ∑ x, A x ⊗ₖ A x
    let Q := ∑ u, vecMulVec (vec (S u)) (vec (S u))
    let Qreshuffled : Matrix (n × n) (n × n) R :=
      of fun p r => Q (r.2, p.2) (r.1, p.1)
    let squares := ∑ u, ∑ i, ∑ j, trace (S u * A i * A j) ^ 2
    (∀ u i j, (K *ᵥ vec (S u)) (j, i) = -trace (S u * A i * A j)) ∧
      trace (K ^ 2 * Q) = squares ∧ trace (K ^ 2 * Qreshuffled) = squares := by
  intro A K Q Qreshuffled squares
  have hK : K = ∑ x, A x ⊗ₖ A x := rfl
  have hQ : Q = ∑ u, vecMulVec (vec (S u)) (vec (S u)) := rfl
  have coordinate (u : q) (i j : n) :
      (K *ᵥ vec (S u)) (j, i) = -trace (S u * A i * A j) := by
    rw [hK, sum_mulVec]
    simp only [Finset.sum_apply, mulVec, dotProduct,
      Fintype.sum_prod_type, kronecker_apply, vec, trace, diag, mul_apply,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hleft : A x j l = -A j x l := by
      change Ω x l j = -Ω j l x
      exact (hCyclic x l j).trans ((hCyclic l j x).trans (hSkew j x l))
    have hright : A x i k = A i k x :=
      (hCyclic x k i).trans (hCyclic k i x)
    have hsym : S u k l = S u l k := congrFun (congrFun (hS u) l) k
    rw [hleft, hright, hsym, neg_mul, neg_mul]
    congr 1
    ac_rfl
  have hTranspose : Kᵀ = K := by
    ext ⟨j, i⟩ ⟨l, k⟩
    simp only [transpose_apply, hK, Matrix.sum_apply, kronecker_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    change Ω x j l * Ω x i k = Ω x l j * Ω x k i
    rw [hSkew x j l, hSkew x i k, neg_mul_neg]
  refine ⟨coordinate, ?_, ?_⟩
  · change trace (K ^ 2 * Q) = ∑ u, ∑ i, ∑ j, trace (S u * A i * A j) ^ 2
    simp only [hQ, Matrix.mul_sum, trace_sum, mul_vecMulVec, trace_vecMulVec, pow_two,
      ← mulVec_mulVec]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dotProduct_comm,
      ← dotProduct_transpose_mulVec K (K *ᵥ vec (S u)) (vec (S u)), hTranspose]
    simp only [dotProduct, Fintype.sum_prod_type, coordinate, neg_mul_neg]
    exact Finset.sum_comm
  · have hReshuffle : Qreshuffled = ∑ u, S u ⊗ₖ S u := by
      ext p r
      change Q (r.2, p.2) (r.1, p.1) = _
      simp only [hQ, Matrix.sum_apply, vecMulVec_apply, vec]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hSquare : K ^ 2 = ∑ i, ∑ j, (A i * A j) ⊗ₖ (A i * A j) := by
      rw [pow_two, hK, Matrix.sum_mul]
      simp only [Matrix.mul_sum, ← mul_kronecker_mul]
    change trace (K ^ 2 * Qreshuffled) = ∑ u, ∑ i, ∑ j, trace (S u * A i * A j) ^ 2
    rw [hReshuffle, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hSquare, Matrix.sum_mul, trace_sum, ← mul_kronecker_mul, trace_kronecker,
      ← pow_two]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· ^ 2) (trace_mul_cycle (A i) (A j) (S u))

end D5.S3.VertexAlgebra.StateField.C48PrismTransfer
