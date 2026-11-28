/- GID: D5/S3/Geometry/FixedCarrierGramRank/Basic
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedCarrierGramRank/Basic
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Define rational Gram rank budgets and evaluate the reflected four-point form. -/

module

import OmegaBuild.Commands
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.Ring

/-!
Omega original.

Rational kernels on an additive carrier with a uniform bound on their finite real Gram ranks.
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

/-- The rational Gram quadratic form on a finite sample. -/
@[expose] def gramQuadratic {G : Type*} {n : ℕ} (K : G → G → ℚ) (p : Fin n → G)
    (a : Fin n → ℚ) : ℚ :=
  ∑ i, a i * ∑ j, K (p i) (p j) * a j

/-- The Gram form on `0, g, h, g - h` with coefficients `1, -1, -c, c`. -/
theorem reflected_gram_quadratic {G : Type*} [AddCommGroup G] {K : G → G → ℚ}
    (hsymm : ∀ x y, K x y = K y x)
    (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (hnorm : ∀ x, K x x = 1) (g h : G) (c : ℚ) :
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * (1 - K 0 g) - 4 * c * (K 0 h - K g h) + 2 * c ^ 2 * (1 - K 0 (g - h - h)) := by
  have h₁ : K 0 (g - h) = K g h := by
    rw [hsymm 0, ← htrans g h (-h)]
    simp [sub_eq_add_neg]
  have h₂ : K g (g - h) = K 0 h := by
    rw [← htrans g (g - h) (-(g - h)), hsymm 0]
    simp only [add_neg_cancel]
    congr 1
    abel
  have h₃ : K h (g - h) = K 0 (g - h - h) := by
    simpa [sub_eq_add_neg] using (htrans h (g - h) (-h)).symm
  simp only [gramQuadratic, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, hnorm, hsymm g 0, hsymm h 0, hsymm h g,
    hsymm (g - h) 0, hsymm (g - h) g, hsymm (g - h) h, h₁, h₂, h₃]
  ring

end Omega.Geometry.FixedCarrierGramRank
