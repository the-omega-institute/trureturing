import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Omega original.

Exact recovery and loss of the middle coefficient from a cubic resolvent trace.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace Omega.CubicResolvent

variable {K : Type*} [Field K]

/-- The first elementary symmetric function of three spectral values. -/
def spectralSum (x : Fin 3 → K) : K := x 0 + x 1 + x 2

/-- The middle elementary symmetric function of three spectral values. -/
def spectralMiddle (x : Fin 3 → K) : K := x 0 * x 1 + x 0 * x 2 + x 1 * x 2

/-- The product of three spectral values. -/
def spectralProduct (x : Fin 3 → K) : K := x 0 * x 1 * x 2

/-- The determinant of a shifted diagonal matrix. -/
def shiftedProduct (x : Fin 3 → K) (a : K) : K :=
  (x 0 + a) * (x 1 + a) * (x 2 + a)

/-- The trace of the shifted diagonal inverse at regular shifts. -/
def resolventTrace (x : Fin 3 → K) (a : K) : K :=
  (x 0 + a)⁻¹ + (x 1 + a)⁻¹ + (x 2 + a)⁻¹

private theorem shiftedProduct_expansion (x : Fin 3 → K) (a : K) :
    shiftedProduct x a = a^3 + spectralSum x * a^2 + spectralMiddle x * a +
      spectralProduct x := by
  dsimp [shiftedProduct, spectralSum, spectralMiddle, spectralProduct]
  ring

private theorem regular_entry (x : Fin 3 → K) (a : K)
    (h : shiftedProduct x a ≠ 0) (i : Fin 3) : x i + a ≠ 0 := by
  have h01 := (mul_ne_zero_iff.mp h).1
  have h2 := (mul_ne_zero_iff.mp h).2
  have h0 := (mul_ne_zero_iff.mp h01).1
  have h1 := (mul_ne_zero_iff.mp h01).2
  fin_cases i <;> assumption

private theorem resolvent_fraction (x : Fin 3 → K) (a : K)
    (h : shiftedProduct x a ≠ 0) :
    resolventTrace x a =
      (3*a^2 + 2*spectralSum x*a + spectralMiddle x) /
        (a^3 + spectralSum x*a^2 + spectralMiddle x*a + spectralProduct x) := by
  rw [← shiftedProduct_expansion]
  dsimp [resolventTrace, shiftedProduct, spectralSum, spectralMiddle]
  field_simp [regular_entry x a h 0, regular_entry x a h 1, regular_entry x a h 2]
  <;> ring

/-- On a fixed sum/product fiber, the difference of two resolvent traces factors
through the difference of the middle coefficients and a shift-dependent factor. -/
theorem trace_difference (x y : Fin 3 → K) (a : K)
    (hx : shiftedProduct x a ≠ 0) (hy : shiftedProduct y a ≠ 0)
    (hS : spectralSum x = spectralSum y)
    (hP : spectralProduct x = spectralProduct y) :
    resolventTrace x a - resolventTrace y a =
      (spectralMiddle x - spectralMiddle y) *
        (spectralProduct x - (spectralSum x*a^2 + 2*a^3)) /
          (shiftedProduct x a * shiftedProduct y a) := by
  have hx' := hx
  have hy' := hy
  rw [shiftedProduct_expansion] at hx' hy'
  rw [← hS, ← hP] at hy'
  rw [resolvent_fraction x a hx, resolvent_fraction y a hy,
    shiftedProduct_expansion x a, shiftedProduct_expansion y a, ← hS, ← hP]
  field_simp [hx', hy']
  <;> ring

/-- A regular cubic trace sample determines the middle coefficient precisely
unless the sum/product-dependent blind-shift equation holds. -/
theorem trace_eq_iff (x y : Fin 3 → K) (a : K)
    (hx : shiftedProduct x a ≠ 0) (hy : shiftedProduct y a ≠ 0)
    (hS : spectralSum x = spectralSum y)
    (hP : spectralProduct x = spectralProduct y) :
    resolventTrace x a = resolventTrace y a ↔
      spectralMiddle x = spectralMiddle y ∨
        spectralProduct x = spectralSum x*a^2 + 2*a^3 := by
  rw [← sub_eq_zero, trace_difference x y a hx hy hS hP]
  simp only [div_eq_zero_iff, mul_ne_zero hx hy, or_false, mul_eq_zero, sub_eq_zero]

/-- The diagonal matrix interpretation uses the nonsingular matrix inverse. -/
theorem diagonal_inv_trace (x : Fin 3 → K) (hx : ∀ i, x i ≠ 0) :
    Matrix.trace (Matrix.diagonal x)⁻¹ = resolventTrace x 0 := by
  have hinv : (Matrix.diagonal x)⁻¹ = Matrix.diagonal (fun i => (x i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i => (x i)⁻¹ * x i) = (1 : Fin 3 → K) := by
      funext i
      exact inv_mul_cancel₀ (hx i)
    rw [hf, Matrix.diagonal_one]
  rw [hinv, Matrix.trace_diagonal]
  simp [resolventTrace, Fin.sum_univ_succ, add_assoc]

/-- The scalar fraction reading is exactly a shifted matrix resolvent trace. -/
theorem diagonal_shift_inv_trace (x : Fin 3 → K) (a : K)
    (h : shiftedProduct x a ≠ 0) :
    Matrix.trace ((Matrix.diagonal x + a • (1 : Matrix (Fin 3) (Fin 3) K))⁻¹) =
      resolventTrace x a := by
  have hshift : Matrix.diagonal x + a • (1 : Matrix (Fin 3) (Fin 3) K) =
      Matrix.diagonal (fun i => x i + a) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply, hij]
  rw [hshift, diagonal_inv_trace _ (regular_entry x a h)]
  simp [resolventTrace]

end Omega.CubicResolvent
