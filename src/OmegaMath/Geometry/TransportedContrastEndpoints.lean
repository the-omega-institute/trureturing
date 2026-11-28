import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

A homogeneous binary form over a linearly ordered commutative ring has a division-free
positivity criterion. Reflected four-point readings specialize its three coefficients.
-/

compile_only_with_mathlib

namespace Omega.Geometry.TransportedContrastEndpoints

open scoped Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The discriminant criterion for a homogeneous binary quadratic form. The mixed
coefficient is arbitrary, including odd coefficients over the integers. -/
theorem binary_quadratic_nonneg_iff (a b c : R) :
    (∀ u v : R, 0 ≤ a * u ^ 2 + b * u * v + c * v ^ 2) ↔
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ 4 * a * c := by
  constructor
  · intro h
    let N : Matrix (Fin 2) (Fin 2) R := !![2 * a, b; b, 2 * c]
    have eval (x y : Fin 2 → R) : N.toBilin' x y =
        2 * a * x 0 * y 0 + b * x 0 * y 1 + b * x 1 * y 0 + 2 * c * x 1 * y 1 := by
      simp [Matrix.toBilin'_apply, Fin.sum_univ_two, N]
      ring
    have hpos (x : Fin 2 → R) : 0 ≤ N.toBilin' x x := by
      rw [eval]
      convert mul_nonneg (show (0 : R) ≤ 2 by norm_num) (h (x 0) (x 1)) using 1
      ring
    have hsymN : LinearMap.IsSymm N.toBilin' := by
      constructor
      intro x y
      simp only [eval, RingHom.id_apply]
      ring
    have hcs := N.toBilin'.apply_sq_le_of_symm hpos hsymN ![1, 0] ![0, 1]
    refine ⟨by simpa using h 1 0, by simpa using h 0 1, ?_⟩
    simp [eval] at hcs
    linarith only [hcs]
  · rintro ⟨ha, hc, hdisc⟩ u v
    rcases ha.eq_or_lt with hzero | hpos
    · have hb : b = 0 := eq_zero_of_pow_eq_zero (n := 2) <| le_antisymm
          (by simpa [← hzero] using hdisc) (sq_nonneg b)
      simpa [← hzero, hb] using mul_nonneg hc (sq_nonneg v)
    · have hfactor : 0 < 4 * a := mul_pos (by norm_num) hpos
      apply nonneg_of_mul_nonneg_right _ hfactor
      have hid : 4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2) =
          (2 * a * u + b * v) ^ 2 + (4 * a * c - b ^ 2) * v ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg v))

/-- Balanced four-point positivity is equivalent to two nonnegative deficits and
a bound on the squared mixed contrast. -/
theorem reflected_balanced_nonneg_iff (G : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, G i i = 1) (hsym : G.IsSymm)
    (h03 : G 0 3 = G 1 2) (h13 : G 1 3 = G 0 2) :
    (∀ u v : R, let c := ![u, -u, v, -v]
      0 ≤ ∑ i, ∑ j, c i * c j * G i j) ↔
    0 ≤ 1 - G 0 1 ∧ 0 ≤ 1 - G 2 3 ∧
      (G 0 2 - G 1 2) ^ 2 ≤ (1 - G 0 1) * (1 - G 2 3) := by
  let A := 1 - G 0 1
  let C := 1 - G 2 3
  let d := G 0 2 - G 1 2
  let q (u v : R) := A * u ^ 2 + 2 * d * u * v + C * v ^ 2
  have expand (u v : R) :
      (∑ i, ∑ j, ![u, -u, v, -v] i * ![u, -u, v, -v] j * G i j) = 2 * q u v := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      hdiag, hsym.apply 0 1,
      hsym.apply 0 2, hsym.apply 0 3, hsym.apply 1 2, hsym.apply 1 3, hsym.apply 2 3,
      h03, h13, q, A, C, d]
    ring
  change _ ↔ 0 ≤ A ∧ 0 ≤ C ∧ d ^ 2 ≤ A * C
  have restrict : (∀ u v : R, let c := ![u, -u, v, -v]
      0 ≤ ∑ i, ∑ j, c i * c j * G i j) ↔ ∀ u v : R, 0 ≤ q u v := by
    constructor <;> intro h u v
    · have hh := h u v
      dsimp only at hh
      rw [expand] at hh
      linarith
    · dsimp only
      rw [expand]
      exact mul_nonneg (by norm_num) (h u v)
  rw [restrict]
  change (∀ u v : R, 0 ≤ A * u ^ 2 + (2 * d) * u * v + C * v ^ 2) ↔ _
  rw [binary_quadratic_nonneg_iff]
  have scale : (2 * d) ^ 2 ≤ 4 * A * C ↔ d ^ 2 ≤ A * C := by
    constructor <;> intro h <;> linarith only [h]
  rw [scale]

end Omega.Geometry.TransportedContrastEndpoints
