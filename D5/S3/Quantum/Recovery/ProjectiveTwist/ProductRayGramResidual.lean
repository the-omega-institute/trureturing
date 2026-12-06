/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact four-ray product-Gram determinant measures oriented projective cross-ratio mismatch. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Complex.Basic
open scoped ComplexConjugate

namespace RT.ProductRayGramResidual
open Matrix

def wedge {R : Type*} [CommRing R] (x y : Fin 4 → R) (i j : Fin 4) :=
  x i * y j - y i * x j

private theorem product_spinor_determinant {R : Type*} [CommRing R] (x y a b : Fin 4 → R) :
    (of (fun i => ![x i * a i, x i * b i, y i * a i, y i * b i]) :
      Matrix (Fin 4) (Fin 4) R).det =
    wedge x y 0 2 * wedge x y 1 3 * wedge a b 0 1 * wedge a b 2 3 -
    wedge x y 0 1 * wedge x y 2 3 * wedge a b 0 2 * wedge a b 1 3 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Fin.succAbove, wedge]
  ring


def rayGram (x y : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  of (fun i j => x i * conj (x j) + y i * conj (y j))

theorem physical_product_gram_determinant (x y a b : Fin 4 → ℂ) :
    let mH := rayGram x y
    let mC := rayGram a b
    let q := wedge x y 0 2 * wedge x y 1 3 * wedge a b 0 1 * wedge a b 2 3 -
      wedge x y 0 1 * wedge x y 2 3 * wedge a b 0 2 * wedge a b 1 3
    (of (fun i j => mH i j * mC i j)).det = q * conj q := by
  dsimp only
  let T : Matrix (Fin 4) (Fin 4) ℂ :=
    of (fun i => ![x i * a i, x i * b i, y i * a i, y i * b i])
  have h : T * Tᴴ = of (fun i j => rayGram x y i j * rayGram a b i j) := by
    ext i j
    simp [T, rayGram, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      ← Complex.star_def, star_mul']
    ring
  rw [← h, Matrix.det_mul, Matrix.det_conjTranspose,
    show T.det = _ from product_spinor_determinant x y a b]
  rfl


/-- Exact denominator-free oriented residual, normalized only by the two
nonzero anchor-wedge products. No unit-norm hypotheses are needed. -/
theorem physical_product_cross_ratio (x y a b : Fin 4 → ℂ)
    (hH : wedge x y 0 2 * wedge x y 1 3 ≠ 0)
    (hC : wedge a b 0 2 * wedge a b 1 3 ≠ 0) :
    let B := wedge x y 0 2 * wedge x y 1 3
    let D := wedge a b 0 2 * wedge a b 1 3
    let r := wedge a b 0 1 * wedge a b 2 3 / D -
      wedge x y 0 1 * wedge x y 2 3 / B
    (of (fun i j => rayGram x y i j * rayGram a b i j)).det =
      (B * D) * conj (B * D) * (r * conj r) := by
  dsimp only
  rw [physical_product_gram_determinant]
  have hf : wedge x y 0 2 * wedge x y 1 3 * wedge a b 0 1 * wedge a b 2 3 -
      wedge x y 0 1 * wedge x y 2 3 * wedge a b 0 2 * wedge a b 1 3 =
      ((wedge x y 0 2 * wedge x y 1 3) * (wedge a b 0 2 * wedge a b 1 3)) *
        (wedge a b 0 1 * wedge a b 2 3 / (wedge a b 0 2 * wedge a b 1 3) -
         wedge x y 0 1 * wedge x y 2 3 / (wedge x y 0 2 * wedge x y 1 3)) := by
    have hc0 : wedge a b 0 2 ≠ 0 := fun h => hC (by simp [h])
    have hc1 : wedge a b 1 3 ≠ 0 := fun h => hC (by simp [h])
    have hh0 : wedge x y 0 2 ≠ 0 := fun h => hH (by simp [h])
    have hh1 : wedge x y 1 3 ≠ 0 := fun h => hH (by simp [h])
    field_simp
  rw [hf, map_mul]
  ring

#print axioms physical_product_gram_determinant
#print axioms physical_product_cross_ratio
end RT.ProductRayGramResidual
