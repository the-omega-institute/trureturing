/- GID: D5/S3/VertexAlgebra/Moonshine/OddOrientedCycleTransport
   generality: G
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.ToLinearEquiv]
   utility: none
   digest: Nonzero closed transport for odd-dimensional special orthogonal matrices. -/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Closed transport in odd dimension

Formalization requested in trureturing-requests #1240, comment 7348084366.
For the traceless Griess application take the coordinate type to be `Fin 196883`,
whose cardinality is odd since `196883 = 2 * 98441 + 1`.
-/

set_option autoImplicit false

public section

open scoped Matrix

namespace D5.S3.VertexAlgebra.Moonshine.OddOrientedCycleTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_nonzero_fixed_vector (hOdd : Odd (Fintype.card ι))
    (A : Matrix ι ι ℝ) (hOrth : Aᵀ * A = 1) (hDet : A.det = 1) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = v := by
  have hShift : (1 - Aᵀ) * A = A - 1 := by
    rw [Matrix.sub_mul, one_mul, hOrth]
  have hNeg : (A - 1).det = -(A - 1).det := calc
    (A - 1).det = ((1 - Aᵀ) * A).det := by rw [hShift]
    _ = (1 - Aᵀ).det := by rw [Matrix.det_mul, hDet, mul_one]
    _ = (1 - A).det := by
      rw [← Matrix.det_transpose (1 - A), Matrix.transpose_sub, Matrix.transpose_one]
    _ = -(A - 1).det := by
      rw [← neg_sub A 1, Matrix.det_neg, hOdd.neg_one_pow, neg_one_mul]
  obtain ⟨v, hv, hKernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := A - 1)).2 (CharZero.eq_neg_self_iff.mp hNeg)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hKernel
  exact ⟨v, hv, sub_eq_zero.mp hKernel⟩

/-- Starting from a nonzero fixed vector of the full product, apply the edges in index
order. Each state is nonzero, each edge transports to the next state, and the last
state equals the first. -/
theorem exists_closed_nonzero_transport {m : ℕ} (hOdd : Odd (Fintype.card ι))
    (A : Fin m → Matrix ι ι ℝ) (hOrth : ∀ i, (A i)ᵀ * A i = 1)
    (hDet : ∀ i, (A i).det = 1) :
    ∃ x : Fin (m + 1) → (ι → ℝ),
      (∀ i, x i ≠ 0) ∧
      (∀ i : Fin m, x i.succ = A i *ᵥ x i.castSucc) ∧
      x (Fin.last m) = x 0 := by
  -- The outer transpose places the newest edge on the left of the prefix product.
  let prefixProduct (i : Fin (m + 1)) : Matrix ι ι ℝ :=
    (Fin.partialProd (fun j : Fin m => (A j)ᵀ) i)ᵀ
  have hZero : prefixProduct 0 = 1 := by
    simp only [prefixProduct, Fin.partialProd_zero, Matrix.transpose_one]
  have hStep (i : Fin m) : prefixProduct i.succ = A i * prefixProduct i.castSucc := by
    simp only [prefixProduct, Fin.partialProd_succ, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPrefix (i : Fin (m + 1)) :
      (prefixProduct i)ᵀ * prefixProduct i = 1 ∧ (prefixProduct i).det = 1 := by
    refine Fin.induction ?_ ?_ i
    · exact ⟨by rw [hZero, Matrix.transpose_one, one_mul], by rw [hZero, Matrix.det_one]⟩
    · intro j ih
      refine ⟨?_, ?_⟩
      · calc
          (prefixProduct j.succ)ᵀ * prefixProduct j.succ =
              (prefixProduct j.castSucc)ᵀ * ((A j)ᵀ * A j) * prefixProduct j.castSucc := by
                rw [hStep j, Matrix.transpose_mul]
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hOrth j, mul_one, ih.1]
      · rw [hStep j, Matrix.det_mul, hDet j, ih.2, mul_one]
  obtain ⟨v, hv, hFixed⟩ := exists_nonzero_fixed_vector hOdd (prefixProduct (Fin.last m))
    (hPrefix (Fin.last m)).1 (hPrefix (Fin.last m)).2
  refine ⟨fun i => prefixProduct i *ᵥ v, ?_, ?_, ?_⟩
  · intro i hState
    change prefixProduct i *ᵥ v = 0 at hState
    apply hv
    calc
      v = ((prefixProduct i)ᵀ * prefixProduct i) *ᵥ v := by
        rw [(hPrefix i).1, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hState, Matrix.mulVec_zero]
  · intro i
    change prefixProduct i.succ *ᵥ v = A i *ᵥ (prefixProduct i.castSucc *ᵥ v)
    rw [hStep i, Matrix.mulVec_mulVec]
  · change prefixProduct (Fin.last m) *ᵥ v = prefixProduct 0 *ᵥ v
    rw [hZero, Matrix.one_mulVec]
    exact hFixed

end D5.S3.VertexAlgebra.Moonshine.OddOrientedCycleTransport
