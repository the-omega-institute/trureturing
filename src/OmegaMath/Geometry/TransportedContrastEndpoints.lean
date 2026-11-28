import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

A normalized symmetric four-point table with interchanged mixed readings induces a
binary form on the two pairwise differences. Its nonnegativity has an exact pointwise
criterion over linearly ordered commutative rings, including singular tables.
-/

compile_only_with_mathlib

namespace Omega.Geometry.TransportedContrastEndpoints

open scoped Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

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
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hdiag, hsym.apply 0 1,
      hsym.apply 0 2, hsym.apply 0 3, hsym.apply 1 2, hsym.apply 1 3, hsym.apply 2 3,
      h03, h13, q, A, C, d]
    ring
  change _ ↔ 0 ≤ A ∧ 0 ≤ C ∧ d ^ 2 ≤ A * C
  constructor
  · intro h
    have hq (u v : R) : 0 ≤ q u v := by
      have hh := h u v
      dsimp only at hh
      rw [expand] at hh
      linarith
    let N : Matrix (Fin 2) (Fin 2) R := !![A, d; d, C]
    have eval (x y : Fin 2 → R) : N.toBilin' x y =
        A * x 0 * y 0 + d * x 0 * y 1 + d * x 1 * y 0 + C * x 1 * y 1 := by
      simp [Matrix.toBilin'_apply, Fin.sum_univ_two, N]
      ring
    have hpos (x : Fin 2 → R) : 0 ≤ N.toBilin' x x := by
      rw [eval]
      convert hq (x 0) (x 1) using 1
      unfold q
      ring
    have hsymN : LinearMap.IsSymm N.toBilin' := by
      constructor
      intro x y
      simp only [eval, RingHom.id_apply]
      ring
    have hcs := N.toBilin'.apply_sq_le_of_symm hpos hsymN ![1, 0] ![0, 1]
    refine ⟨?_, ?_, ?_⟩
    · simpa [q] using hq 1 0
    · simpa [q] using hq 0 1
    · simpa [eval] using hcs
  · rintro ⟨hA, hC, hdet⟩ u v
    dsimp only
    rw [expand]
    apply mul_nonneg (by norm_num)
    rcases hA.eq_or_lt with hzero | hpos
    · have hd : d = 0 := eq_zero_of_pow_eq_zero (n := 2) <| le_antisymm
          (by simpa only [← hzero, zero_mul] using hdet) (sq_nonneg d)
      simpa [q, ← hzero, hd] using mul_nonneg hC (sq_nonneg v)
    · have hid : A * q u v = (A * u + d * v) ^ 2 + (A * C - d ^ 2) * v ^ 2 := by
        unfold q
        ring
      apply nonneg_of_mul_nonneg_right _ hpos
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg v))

end Omega.Geometry.TransportedContrastEndpoints
