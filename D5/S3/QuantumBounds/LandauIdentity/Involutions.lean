/- GID: D5/S3/QuantumBounds/LandauIdentity/Involutions
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/LandauIdentity/Involutions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the CHSH square and ordinary even trace moments for complex matrix involutions. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.Basic

namespace D5.S3.QuantumBounds.LandauIdentity

open scoped Kronecker

/-- The square of the four-term CHSH matrix is four times the identity minus the
tensor product of the local commutators for any four matrix involutions. -/
theorem landau_identity_of_sq_eq_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀ ^ 2 = 1) (hA₁ : A₁ ^ 2 = 1)
    (hB₀ : B₀ ^ 2 = 1) (hB₁ : B₁ ^ 2 = 1) :
    let S := A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁
    let C := -((A₀ * A₁ - A₁ * A₀) ⊗ₖ (B₀ * B₁ - B₁ * B₀))
    S ^ 2 = 4 • (1 : Matrix (m × n) (m × n) ℂ) + C := by
  dsimp
  have hCommutatorTensor :
      (A₀ * A₁ - A₁ * A₀) ⊗ₖ (B₀ * B₁ - B₁ * B₀) =
        (A₀ * A₁) ⊗ₖ (B₀ * B₁) - (A₀ * A₁) ⊗ₖ (B₁ * B₀) -
          (A₁ * A₀) ⊗ₖ (B₀ * B₁) + (A₁ * A₀) ⊗ₖ (B₁ * B₀) := by
    ext i j
    simp
    ring
  rw [hCommutatorTensor]
  simp only [pow_two, sub_mul, mul_sub, add_mul, mul_add]
  simp only [← Matrix.mul_kronecker_mul]
  simp only [← pow_two, hA₀, hA₁, hB₀, hB₁, Matrix.one_kronecker_one]
  abel

private theorem trace_commutator_pow_of_odd {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m ℂ) (hX : X ^ 2 = 1) {j : ℕ} (hj : Odd j) :
    ((X * Y - Y * X) ^ j).trace = 0 := by
  let K := X * Y - Y * X
  have hComm : Commute (X ^ 2) Y := by
    rw [hX]
    exact Commute.one_left Y
  have hXY : SemiconjBy X (X * Y) (Y * X) := by
    change X * (X * Y) = (Y * X) * X
    rw [← mul_assoc X X Y, mul_assoc Y X X, ← pow_two]
    exact hComm.eq
  have hYX : SemiconjBy X (Y * X) (X * Y) := (mul_assoc X Y X).symm
  have hK : SemiconjBy X K (-K) := by
    simpa only [K, neg_sub] using hXY.sub_right hYX
  have hPow := (hK.pow_right j).eq
  rw [hj.neg_pow] at hPow
  have hTrace := Matrix.trace_mul_cycle X (K ^ j) X
  rw [hPow, neg_mul, neg_mul, mul_assoc (K ^ j) X X, ← pow_two, hX, mul_one, one_mul,
    Matrix.trace_neg] at hTrace
  exact CharZero.eq_neg_self_iff.mp hTrace.symm

open scoped TensorProduct in
/-- The ordinary even trace moments of CHSH are sums of products of the even local
commutator moments. Yin et al., Equation (8), gives the signed expansion with normalized
traces in equal local dimensions (https://arxiv.org/abs/1512.00223). -/
theorem trace_even_pow_of_sq_eq_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀ ^ 2 = 1) (hA₁ : A₁ ^ 2 = 1)
    (hB₀ : B₀ ^ 2 = 1) (hB₁ : B₁ ^ 2 = 1) (r : ℕ) :
    let S := A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁
    let K := A₀ * A₁ - A₁ * A₀
    let L := B₀ * B₁ - B₁ * B₀
    (S ^ (2 * r)).trace =
      ∑ j ∈ (Finset.range (r + 1)).filter Even,
        (r.choose j : ℂ) * (4 : ℂ) ^ (r - j) * (K ^ j).trace * (L ^ j).trace := by
  intro S K L
  let T := -(K ⊗ₖ L)
  let scalar := algebraMap ℂ (Matrix (m × n) (m × n) ℂ)
  have hSquare : S ^ 2 = scalar 4 + T := by
    rw [show scalar 4 = 4 • (1 : Matrix (m × n) (m × n) ℂ) by
      rw [Algebra.algebraMap_eq_smul_one, ← Nat.cast_smul_eq_nsmul ℂ]
      rfl]
    exact landau_identity_of_sq_eq_one A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  have hComm : Commute T (scalar 4) := Algebra.commute_algebraMap_right 4 T
  have hTraceTerm (j : ℕ) :
      (T ^ j * (scalar 4) ^ (r - j) * (r.choose j : Matrix (m × n) (m × n) ℂ)).trace =
        (r.choose j : ℂ) * (4 : ℂ) ^ (r - j) * (T ^ j).trace := by
    rw [← map_natCast scalar, ← map_pow, mul_assoc, ← map_mul, mul_comm ((4 : ℂ) ^ (r - j)),
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
  have hTraceTensor (j : ℕ) :
      ((K ⊗ₖ L) ^ j).trace = (K ^ j).trace * (L ^ j).trace := by
    let e := Matrix.kroneckerAlgEquiv m n ℂ
    change ((e (K ⊗ₜ[ℂ] L)) ^ j).trace = _
    rw [← map_pow, Algebra.TensorProduct.tmul_pow]
    exact Matrix.trace_kronecker (K ^ j) (L ^ j)
  rw [pow_mul, hSquare, add_comm (scalar 4) T, hComm.add_pow, Matrix.trace_sum]
  simp_rw [hTraceTerm]
  calc
    _ = ∑ j ∈ (Finset.range (r + 1)).filter Even,
          (r.choose j : ℂ) * (4 : ℂ) ^ (r - j) * (T ^ j).trace := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjNot
      have hjOdd : Odd j := Nat.not_even_iff_odd.mp
        (fun h ↦ hjNot (Finset.mem_filter.mpr ⟨hj, h⟩))
      rw [show T ^ j = -((K ⊗ₖ L) ^ j) from hjOdd.neg_pow _, Matrix.trace_neg, hTraceTensor,
        trace_commutator_pow_of_odd A₀ A₁ hA₀ hjOdd, zero_mul, neg_zero, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjEven := (Finset.mem_filter.mp hj).2
      rw [show T ^ j = (K ⊗ₖ L) ^ j from hjEven.neg_pow _, hTraceTensor]
      simp only [mul_assoc]

end D5.S3.QuantumBounds.LandauIdentity
