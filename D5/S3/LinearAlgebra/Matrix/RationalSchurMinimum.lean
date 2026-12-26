/- GID: D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RationalSchurMinimum
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Completed squares for diagonal rational blocks; attained minimum for positive pivots. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Vector

/-! Completing squares in a rational quadratic form over finitely many eliminated coordinates, and
its minimum when the pivots are positive.

The eliminated block is diagonal: each eliminated coordinate has its own pivot, and different
eliminated coordinates are not coupled. All numbers are exact finite ratios, compared by value.
The theorems apply proofs from `Omega.LagrangeSchur` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum

open Omega
open Omega.LagrangeSchur

/-- Completed squares with one retained variable `x`. The pivots `cₖ` are nonzero and may have
either sign, and the couplings `bₖ` and coordinates `yₖ` are arbitrary. Then
`ax² + ∑ (2bₖxyₖ + cₖyₖ²) = (a - ∑ bₖ²/cₖ)x² + ∑ cₖ(yₖ + (bₖ/cₖ)x)²`. -/
theorem diagonal_schur_completion (a x : FiniteRatio) (xs : Sequence DiagonalCoordinate)
    (hn : xs.All (fun p => Omega.Not (Omega.Eq p.c.num Omega.Int.zero))) :
    FiniteRatio.Equivalent
      ((a.mul x.square).add (diagonalPivotForm x xs))
      (((a.sub (diagonalCorrection xs)).mul x.square).add (diagonalSquares x xs)) :=
  diagonal_schur_complete a x xs hn

/-- Completed squares with a retained vector `x` of `n` coordinates. Row `k` has a nonzero pivot
`cₖ` of either sign and the coupling `βₖ = ∑ Bₖᵢxᵢ`, and `a` is any finite ratio; it stands for the
value of the retained quadratic form at `x`. Then
`a + ∑ (2βₖyₖ + cₖyₖ²) = (a - ∑ βₖ²/cₖ) + ∑ cₖ(yₖ + βₖ/cₖ)²`. -/
theorem vector_schur_completion (a : FiniteRatio) (n : Omega.Nat) (x : Omega.Nat → FiniteRatio)
    (rows : Sequence CoupledRow)
    (h : rows.All (fun p => Omega.Not (Omega.Eq p.pivot.num Omega.Int.zero))) :
    FiniteRatio.Equivalent (vectorForm a n x rows)
      ((vectorSchurValue a n x rows).add
        (diagonalSquares FiniteRatio.one (evaluateRows n x rows))) :=
  vector_schur_complete a n x rows h

/-- One retained variable `x` and finitely many eliminated coordinates `yₖ` with couplings `bₖ` and
pivots `cₖ > 0`. The value `(a - ∑ bₖ²/cₖ)x²` is at most `ax² + ∑ (2bₖxyₖ + cₖyₖ²)` for every
choice of the `yₖ`, and `yₖ = -(bₖ/cₖ)x` for all `k` attains it. -/
theorem diagonal_schur_minimum (a x : FiniteRatio) (xs : Sequence DiagonalCoordinate)
    (hp : xs.All (fun p => FiniteRatio.zero.Lt p.c)) :
    Omega.And
      (((a.sub (diagonalCorrection xs)).mul x.square).Le
        ((a.mul x.square).add (diagonalPivotForm x xs)))
      (FiniteRatio.Equivalent
        ((a.mul x.square).add (diagonalPivotForm x (diagonalMinPoint x xs)))
        ((a.sub (diagonalCorrection xs)).mul x.square)) :=
  diagonal_schur_min a x xs hp

/-- The same with a retained vector `x` of `n` coordinates. Row `k` couples the eliminated
coordinate `yₖ` to `x` through the dot product `βₖ = ∑ Bₖᵢxᵢ`, its pivot is `cₖ > 0`, and `a` is any
finite ratio; it stands for the value of the retained quadratic form at `x`. The value
`a - ∑ βₖ²/cₖ` is at most `a + ∑ (2βₖyₖ + cₖyₖ²)` for every choice of the `yₖ`, and
`yₖ = -βₖ/cₖ` for all `k` attains it. -/
theorem vector_schur_minimum (a : FiniteRatio) (n : Omega.Nat) (x : Omega.Nat → FiniteRatio)
    (rows : Sequence CoupledRow) (h : rows.All (fun p => FiniteRatio.zero.Lt p.pivot)) :
    Omega.And ((vectorSchurValue a n x rows).Le (vectorForm a n x rows))
      (FiniteRatio.Equivalent
        (diagonalForm a FiniteRatio.one
          (diagonalMinPoint FiniteRatio.one (evaluateRows n x rows)))
        (vectorSchurValue a n x rows)) :=
  vector_schur_min a n x rows h

end D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
