/- GID: D5/S3/Geometry/FixedCarrierGramRank/Basic
   generality: G
   mirror-B: none(waiver:covered-by-fixed-carrier-contrast-rank-blueprint)
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Define the carrier and real Gram rank budgets for rational invariant kernels. -/

module

import OmegaBuild.Commands
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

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

theorem IsGramKernel.mono {G : Type*} [Add G] {r s : ℕ} {K : G → G → ℚ}
    (hK : IsGramKernel r K) (hrs : r ≤ s) : IsGramKernel s K :=
  { hK with rank := fun n v => (hK.rank n v).trans hrs }

theorem IsGramKernelWithZero.mono {G : Type*} [Add G] {r s : ℕ} {K : G → G → ℚ}
    (hK : IsGramKernelWithZero r K) (hrs : r ≤ s) : IsGramKernelWithZero s K :=
  ⟨hK.toIsGramKernel.mono hrs, hK.attained_zero⟩

end Omega.Geometry.FixedCarrierGramRank
