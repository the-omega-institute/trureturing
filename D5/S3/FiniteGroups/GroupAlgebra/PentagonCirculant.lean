/- GID: D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/PentagonCirculant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact polynomial criterion for positive semidefiniteness of a five-cycle circulant. -/

import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pentagon circulant positivity

The pentagon circulant admits a polynomial positive semidefiniteness criterion
over a linearly ordered commutative ring with trivial star. The certificate
uses a sum of squares on vectors with coordinate sum zero.
-/

compile_only_with_mathlib

namespace D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

open Matrix

/-- The pentagon circulant with diagonal one and cyclic neighbor entry `t`. -/
def pentagonCirculant {R : Type*} [Zero R] [One R] (t : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.circulant ![1, t, 0, 0, t]

private def pentagonForm {R : Type*} [CommRing R] (t a b c d e : R) : R :=
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + 2 * t * (a * b + b * c + c * d + d * e + e * a)

private theorem pentagonCirculant_form {R : Type*} [CommRing R] (t : R) (x : Fin 5 → R) :
    x ⬝ᵥ (pentagonCirculant t *ᵥ x) = pentagonForm t (x 0) (x 1) (x 2) (x 3) (x 4) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, pentagonCirculant, Matrix.circulant_apply,
    pentagonForm]
  ring

/-- The exact positive semidefiniteness test for the five-cycle with uniform edge weight.
For nonnegative weights the first inequality holds automatically. -/
theorem pentagonCirculant_posSemidef_iff {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] (t : R) :
    (pentagonCirculant t).PosSemidef ↔ 0 ≤ 1 + 2 * t ∧ t ^ 2 + t ≤ 1 := by
  constructor
  · intro h
    have hconst := h.dotProduct_mulVec_nonneg (fun _ => 1)
    have hsparse := h.dotProduct_mulVec_nonneg ![-1, 1, -t, 0, t]
    simp only [star_trivial, pentagonCirculant_form] at hconst hsparse
    simp [pentagonForm] at hconst hsparse
    constructor
    · linarith only [hconst]
    · nlinarith only [hsparse]
  · rintro ⟨hconst, hpoly⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · rw [Matrix.isHermitian_iff_isSymm]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x
      rw [star_trivial, pentagonCirculant_form]
      let s := x 0 + x 1 + x 2 + x 3 + x 4
      let a := 5 * x 0 - s
      let b := 5 * x 1 - s
      let c := 5 * x 2 - s
      let d := 5 * x 3 - s
      let e := 5 * x 4 - s
      have hfactor : 0 < 2 - t := by nlinarith only [hpoly, sq_nonneg t]
      have hcert :
          (25 * (2 - t)) * pentagonForm t (x 0) (x 1) (x 2) (x 3) (x 4) =
            ((a + t * (e + b)) ^ 2 + (b + t * (a + c)) ^ 2 + (c + t * (b + d)) ^ 2 +
              (d + t * (c + e)) ^ 2 + (e + t * (d + a)) ^ 2) +
            (1 - t - t ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) +
            5 * (2 - t) * (1 + 2 * t) * s ^ 2 := by
        dsimp [a, b, c, d, e, s, pentagonForm]
        ring
      apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0 : R) < 25) hfactor)
      rw [hcert]
      have hrem : 0 ≤ 1 - t - t ^ 2 := by linarith only [hpoly]
      positivity

end D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant
