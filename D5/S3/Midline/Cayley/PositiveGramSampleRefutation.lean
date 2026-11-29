/- GID: D5/S3/Midline/Cayley/PositiveGramSampleRefutation
   generality: I
   mirror-B: D5/B/S3/Midline/Cayley/PositiveGramSampleRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Midline/Cayley/PositiveGramSampleRefutation.claim; result=D5/S3/Midline/Cayley/PositiveGramSampleRefutation.result; claim=D5/S3/Midline/Cayley/PositiveGramSampleRefutation.claim
   digest: Scalar Gram readings can lose the inverse trace. -/


module

public import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Positive Gram data can lose spectral information

The positive diagonal spectra `(1,6,6)` and `(2,2,9)` have trace `13`,
determinant `36`, and shifted inverse trace `2/3` at shift `3/2`, but their
inverse traces are `4/3` and `10/9`. The general cubic resolvent classification
explains the common shifted reading: this shift satisfies the blind equation
`P = S*a^2 + 2*a^3` for `S=13`, `P=36`.

These are actual positive definite matrices, with the ordinary nonsingular
matrix inverse. The result refutes sufficiency of the listed scalar readings;
it neither identifies these matrices with arithmetic theta lifts nor asserts
any equivalence with the Riemann hypothesis.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace D5.S3.Midline.Cayley.PositiveGramSampleRefutation

variable {K : Type*} [Field K]

/-- The first elementary symmetric function of three spectral values. -/
private def spectralSum (x : Fin 3 → K) : K := x 0 + x 1 + x 2

/-- The middle elementary symmetric function of three spectral values. -/
private def spectralMiddle (x : Fin 3 → K) : K := x 0 * x 1 + x 0 * x 2 + x 1 * x 2

/-- The product of three spectral values. -/
private def spectralProduct (x : Fin 3 → K) : K := x 0 * x 1 * x 2

/-- The determinant of a shifted diagonal matrix. -/
private def shiftedProduct (x : Fin 3 → K) (a : K) : K :=
  (x 0 + a) * (x 1 + a) * (x 2 + a)

/-- The trace of the shifted diagonal inverse at regular shifts. -/
private def resolventTrace (x : Fin 3 → K) (a : K) : K :=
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
  ring

/-- On a fixed sum/product fiber, the difference of two resolvent traces factors
through the difference of the middle coefficients and a shift-dependent factor. -/
private theorem trace_difference (x y : Fin 3 → K) (a : K)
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
  rw [div_sub_div _ _ hx' hy']
  congr 1
  ring

/-- A regular cubic trace sample determines the middle coefficient precisely
unless the sum/product-dependent blind-shift equation holds. -/
private theorem trace_eq_iff (x y : Fin 3 → K) (a : K)
    (hx : shiftedProduct x a ≠ 0) (hy : shiftedProduct y a ≠ 0)
    (hS : spectralSum x = spectralSum y)
    (hP : spectralProduct x = spectralProduct y) :
    resolventTrace x a = resolventTrace y a ↔
      spectralMiddle x = spectralMiddle y ∨
        spectralProduct x = spectralSum x*a^2 + 2*a^3 := by
  rw [← sub_eq_zero, trace_difference x y a hx hy hS hP]
  simp only [div_eq_zero_iff, mul_ne_zero hx hy, or_false, mul_eq_zero, sub_eq_zero]

/-- The diagonal matrix interpretation uses the nonsingular matrix inverse. -/
private theorem diagonal_inv_trace (x : Fin 3 → K) (hx : ∀ i, x i ≠ 0) :
    Matrix.trace (Matrix.diagonal x)⁻¹ = resolventTrace x 0 := by
  have hinv : (Matrix.diagonal x)⁻¹ = Matrix.diagonal (fun i => (x i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i => (x i)⁻¹ * x i) = (1 : Fin 3 → K) := by
      funext i
      exact inv_mul_cancel₀ (hx i)
    rw [hf, Matrix.diagonal_one']
  rw [hinv, Matrix.trace_diagonal]
  simp [resolventTrace, Fin.sum_univ_succ, add_assoc]

/-- The scalar fraction reading is exactly a shifted matrix resolvent trace. -/
private theorem diagonal_shift_inv_trace (x : Fin 3 → K) (a : K)
    (h : shiftedProduct x a ≠ 0) :
    Matrix.trace ((Matrix.diagonal x + a • (1 : Matrix (Fin 3) (Fin 3) K))⁻¹) =
      resolventTrace x a := by
  have hshift : Matrix.diagonal x + a • (1 : Matrix (Fin 3) (Fin 3) K) =
      Matrix.diagonal (fun i => x i + a) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  rw [hshift, diagonal_inv_trace _ (regular_entry x a h)]
  simp [resolventTrace]


/-- The proposed sufficiency of trace, determinant and one resolvent sample
for the first inverse moment of a positive definite three-dimensional matrix. -/
def claim : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
    A.PosDef → B.PosDef →
    Matrix.trace A = Matrix.trace B → Matrix.det A = Matrix.det B →
    Matrix.trace ((A + (3/2 : ℝ) • 1)⁻¹) =
      Matrix.trace ((B + (3/2 : ℝ) • 1)⁻¹) →
    Matrix.trace A⁻¹ = Matrix.trace B⁻¹

/-- Equal positive-Gram scalar readings need not determine the inverse trace. -/
theorem result : ¬ claim := by
  intro h
  let x : Fin 3 → ℝ := ![1, 6, 6]
  let y : Fin 3 → ℝ := ![2, 2, 9]
  have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> norm_num [x]
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> norm_num [y]
  have hS : spectralSum x = spectralSum y := by norm_num [spectralSum, x, y]
  have hP : spectralProduct x = spectralProduct y := by norm_num [spectralProduct, x, y]
  have hrx : shiftedProduct x (3/2) ≠ 0 := by norm_num [shiftedProduct, x]
  have hry : shiftedProduct y (3/2) ≠ 0 := by norm_num [shiftedProduct, y]
  have hsample :
      Matrix.trace ((Matrix.diagonal x + (3/2 : ℝ) • 1)⁻¹) =
        Matrix.trace ((Matrix.diagonal y + (3/2 : ℝ) • 1)⁻¹) := by
    rw [diagonal_shift_inv_trace x _ hrx, diagonal_shift_inv_trace y _ hry]
    apply (trace_eq_iff x y (3/2) hrx hry hS hP).2
    right
    norm_num [spectralProduct, spectralSum, x]
  have hbad := h (Matrix.diagonal x) (Matrix.diagonal y)
    (Matrix.posDef_diagonal_iff.mpr hx) (Matrix.posDef_diagonal_iff.mpr hy)
    (by norm_num [Matrix.trace_diagonal, Fin.sum_univ_succ, x, y])
    (by norm_num [Matrix.det_diagonal, Fin.prod_univ_succ, x, y]) hsample
  rw [diagonal_inv_trace x (fun i => (hx i).ne'),
    diagonal_inv_trace y (fun i => (hy i).ne')] at hbad
  norm_num [resolventTrace, x, y] at hbad

end D5.S3.Midline.Cayley.PositiveGramSampleRefutation
