/- GID: D5/S3/LinearAlgebra/QuadraticSchurContraction
   generality: G
   mirror-B: none(waiver:finite-polynomial-matrix-identity)
   mirror-E: none(waiver:finite-polynomial-matrix-identity)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.SchurComplement]
   utility: none
   digest: Exact second-order determinant obstruction after rescaling a singular matrix pencil. -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-! A quadratic block pencil can be singular along a whole parameter interval even
when its zeroth-order kernel is degenerate. Rescale both kernel coordinates before
specializing the determinant to zero. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.LinearAlgebra.QuadraticSchurContraction

open Matrix
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A singular quadratic block family forces its second-order Schur complement
to be singular when the complementary zeroth-order block is invertible. -/
theorem quadratic_schur_det_eq_zero
    (F : Matrix m m ℝ) (B G : Matrix m n ℝ) (C H : Matrix n m ℝ)
    (D E J : Matrix n n ℝ) [Invertible D]
    (δ : ℝ) (hδ : 0 < δ)
    (hsing : ∀ t : ℝ, 0 < t → t < δ →
      (fromBlocks ((t^2) • F) (t • B + (t^2) • G)
        (t • C + (t^2) • H) (D + t • E + (t^2) • J)).det = 0) :
    (F - B * ⅟D * C).det = 0 := by
  classical
  let P : Matrix (m ⊕ n) (m ⊕ n) (Polynomial ℝ) :=
    fromBlocks (F.map Polynomial.C)
      (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • G.map Polynomial.C)
      (C.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • H.map Polynomial.C)
      (D.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • E.map Polynomial.C +
        (Polynomial.X : Polynomial ℝ)^2 • J.map Polynomial.C)
  let N (t : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    fromBlocks F (B + t • G) (C + t • H) (D + t • E + t^2 • J)
  have hmap (t : ℝ) : P.map (Polynomial.evalRingHom t) = N t := by
    ext i j
    cases i <;> cases j <;> simp [P, N] <;> ring
  have heval (t : ℝ) : Polynomial.eval t P.det = (N t).det := by
    change Polynomial.evalRingHom t P.det = _
    rw [RingHom.map_det]
    change (P.map (Polynomial.evalRingHom t)).det = _
    rw [hmap]
  have hrescaled (t : ℝ) (ht : 0 < t) (hlt : t < δ) : (N t).det = 0 := by
    let S : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      fromBlocks (t • (1 : Matrix m m ℝ)) 0 0 1
    have hS : S.det ≠ 0 := by
      simp [S, ne_of_gt ht]
    have hscale : S * N t * S =
        fromBlocks ((t^2) • F) (t • B + (t^2) • G)
          (t • C + (t^2) • H) (D + t • E + (t^2) • J) := by
      simp [S, N, Matrix.fromBlocks_multiply, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul, pow_two]
    have hz := hsing t ht hlt
    rw [← hscale, Matrix.det_mul, Matrix.det_mul] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hS)).resolve_left hS
  have hp : P.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite hδ).mono
    intro t ht
    change Polynomial.eval t P.det = 0
    rw [heval]
    exact hrescaled t ht.1 ht.2
  have hz : (N 0).det = 0 := by rw [← heval, hp, Polynomial.eval_zero]
  have hblock : (fromBlocks F B C D).det = 0 := by
    simpa [N] using hz
  rw [Matrix.det_fromBlocks₂₂] at hblock
  exact (mul_eq_zero.mp hblock).resolve_left ((Matrix.isUnit_det_of_invertible D).ne_zero)

end D5.S3.LinearAlgebra.QuadraticSchurContraction
