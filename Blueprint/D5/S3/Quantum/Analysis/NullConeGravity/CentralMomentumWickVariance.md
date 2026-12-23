# Central momentum in a correlated Wick variance

## Abstract

The Wick variance of a positive readout retains the squared contribution of a conserved central momentum.

**Theorem 1.1 (A Schur bound for the central covariance contribution).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/CentralMomentumWickVariance.central_momentum_wick_variance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/CentralMomentumWickVariance.central_momentum_wick_variance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The readout is a nonnegative real quadratic form on a central coordinate and one radiation pair. Assume positive central variance. The conditional radiation covariance has nonnegative diagonal entries and determinant at least one quarter of the squared commutator magnitude. The central coordinate commutes with the radiation pair.

The full covariance is the conditional covariance plus a rank-one term. Its coefficient is the central variance, and its vector has central coordinate one and radiation coordinates given by the cross covariances divided by the central variance.

The Wick variance is the sum of the nonnegative conditional Wick variance, a nonnegative cross term, and twice the square of the central variance times the squared readout at that vector. The bound allows arbitrary cross covariance subject to the stated conditional uncertainty.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/CentralMomentumWickVariance.central_momentum_wick_variance`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/TwoClockWickCost](TwoClockWickCost.md)
