/- GID: D5/S3/Geometry/FixedCarrierGramRank/Basic
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedCarrierGramRank/Basic
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Define rational Gram rank budgets and evaluate the ring-valued reflected form. -/

module

import OmegaBuild.Commands
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
meta import Mathlib.Tactic.Ring

/-!
Omega original.

Rational kernels with a uniform bound on finite real Gram ranks and a ring-valued Gram identity.
-/

compile_only_with_mathlib

public section

namespace Omega.Geometry.FixedCarrierGramRank

/-- The fixed additive carrier for the three prescribed readings. -/
abbrev Carrier := ZMod 6 × ℤ

/-- A normalized, separating, translation-invariant rational kernel with values in `[0, 1]`.
Every finite sample has a positive semidefinite real Gram matrix of rank at most `bound`. -/
structure IsGramKernel {G : Type*} [Add G] (bound : ℕ) (K : G → G → ℚ) : Prop where
  symmetric : ∀ x y, K x y = K y x
  translate : ∀ x y h, K (x + h) (y + h) = K x y
  normalized : ∀ x, K x x = 1
  bounds : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1
  separates : ∀ x y, K x y = 1 → x = y
  psd : ∀ n (p : Fin n → G), (Matrix.of fun j k => (K (p j) (p k) : ℝ)).PosSemidef
  rank : ∀ n (p : Fin n → G), (Matrix.of fun j k => (K (p j) (p k) : ℝ)).rank ≤ bound

/-- A kernel as above which attains zero. -/
structure IsGramKernelWithZero {G : Type*} [Add G] (bound : ℕ) (K : G → G → ℚ)
    extends IsGramKernel bound K where
  attained_zero : ∃ x y, K x y = 0

open scoped Matrix BigOperators

/-- The Gram quadratic form on a finite sample. -/
@[expose] def gramQuadratic {G R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}
    (K : G → G → R) (p : Fin n → G) (a : Fin n → R) : R :=
  ∑ i, a i * ∑ j, K (p i) (p j) * a j

/-- On `0, g, h, g - h` with coefficients `1, -1, -c, c`, simultaneous translation
fixes the diagonal at `K 0 0`, and the off-diagonal contributions use both orientations. -/
theorem reflected_gram_quadratic {G : Type*} [AddCommGroup G] {R : Type*} [CommRing R]
    {K : G → G → R} (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (g h : G) (c : R) :
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * K 0 0 - (K 0 g + K g 0) - 2 * c * ((K 0 h - K g h) + (K h 0 - K h g)) +
        c ^ 2 * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0)) := by
  have diag (x : G) : K x x = K 0 0 := by simpa using htrans 0 0 x
  have shift (x : G) : h + (x - h) = x := by rw [add_comm, sub_add_cancel]
  have h₁ : K 0 (g - h) = K h g := by
    simpa [sub_eq_add_neg] using htrans h g (-h)
  have h₂ : K (g - h) 0 = K g h := by
    simpa [sub_eq_add_neg] using htrans g h (-h)
  have h₃ : K g (g - h) = K h 0 := by simpa [shift] using htrans h 0 (g - h)
  have h₄ : K (g - h) g = K 0 h := by simpa [shift] using htrans 0 h (g - h)
  have h₅ : K h (g - h) = K 0 (g - h - h) := by
    simpa [sub_eq_add_neg] using (htrans h (g - h) (-h)).symm
  have h₆ : K (g - h) h = K (g - h - h) 0 := by
    simpa [sub_eq_add_neg] using (htrans (g - h) h (-h)).symm
  simp only [gramQuadratic, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, diag, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

end Omega.Geometry.FixedCarrierGramRank
