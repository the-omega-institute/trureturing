# The joint Wick variance budget

## Abstract

The total finite Wick covariance variance has a sharp balanced minimum.

**Theorem 1.1 (The exact minimum and equality case).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget.wick_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget.wick_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On selected finite modes, two nonnegative covariance quadratic forms and their diagonal uncertainty products determine the joint Wick cost. The objective includes the two squared covariance matrix norms with factor two and the two quadratic terms from nonzero means with factor four.

Subtract the sum of squared commutator magnitudes. Each row of the difference splits into an off-diagonal square sum, twice the squared diagonal imbalance, and the nonnegative uncertainty-product surplus. The two quadratic mean terms are also nonnegative.

Equality forces both covariance arrays to agree on the cutoff with the balanced diagonal matrix. Its strictly positive diagonal then forces both means to vanish there. Choosing the two balanced diagonal matrices and zero means attains the bound. This is the finite covariance-budget statement used by the separate strain and vorticity Wick-square estimate.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget.wick_budget`
