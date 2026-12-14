# Maximizing Four-Observable Planes

## Abstract

Equality at the positive upper endpoint of the fixed-state four-observable ratio.

**Theorem 1.1 (The maximizing compression planes).**

$$\operatorname{detCompression}\left(T, Q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.compression_spectral_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be an orthonormal four-frame in the orthogonal covariance coordinates of a normalized list of nonnegative weights. Let c1 and c2 be the two leading absolute live-pair speeds, with c2 positive. The compression determinant equals the square of c1 times c2 exactly when the range V of Q is invariant under the skew map, contains every pair plane of speed strictly above c2, and lies in the sum of pair planes of speed at least c2. The square of the skew map acts on each pair plane by minus its squared speed. When c1 exceeds c2 there is one faster pair plane. The first block of a maximizing frame spans that plane, and the second lies at speed c2. When the speeds coincide there is no required faster pair. Both invariant blocks lie in the common speed space, which can admit mixtures of pair planes.

**Theorem 1.2 (Equality for Hermitian observables at a fixed state).**

$$\operatorname{ratio}\left(\rho, A\right)=\operatorname{bound}\left(c1, c2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.fixed_state_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each density state, choose a unitary eigenbasis for all Hermitian quadruples. Conjugate the observables into that basis and take the span of their weighted centered covariance coordinates. For every quadruple with positive-definite covariance and positive second speed, its alternating determinant divided by its covariance determinant reaches the positive bound exactly when this span satisfies the three compression-plane conditions. Unitary conjugation preserves the two Gram matrices, and whitening preserves the span and cancels the common determinant factor.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.compression_spectral_maximum_iff`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.fixed_state_maximum_iff`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateFourObservable](FixedStateFourObservable.md)
