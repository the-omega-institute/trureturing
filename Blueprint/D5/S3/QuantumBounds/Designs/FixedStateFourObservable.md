# Four-Observable Compression at a Fixed Density State

## Abstract

Four-observable determinant ratios at a fixed density state through orthogonal skew compression.

**Theorem 1.1 (The alternating form in orthogonal coordinates).**

$$\begin{aligned}\operatorname{Re}\left(z\right)=\operatorname{inner}\left(x, y\right)\\\operatorname{Im}\left(z\right)=\operatorname{inner}\left(x, \operatorname{T}\left(y\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.pairing_orthogonal_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a diagonal density matrix, x and y are the weighted covariance coordinates of two Hermitian matrices and z is their centered trace pairing. The diagonal and both off-diagonal lists use the real orthogonal-sum inner product. On a pair with signed coefficient w, T sends (u,v) to (wv,−wu). The compression convention places T on the column argument, so its entries have the same orientation as the imaginary part of the trace pairing.

**Theorem 1.2 (Reduction of the attained ratio set to four-frame determinants).**

$$\operatorname{ratios}\left(\rho\right)=\operatorname{range}\left(\operatorname{detCompression}\left(T\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_range_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed density matrix, a unitary eigenbasis supplies the diagonal weights and leaves both Gram matrices invariant. The real dimension is r(2d−r)−1, where r is the density rank and d is the matrix size. A positive-definite covariance matrix makes the four-column coordinate map injective. Gram–Schmidt on its image writes the matrix of each pulled-back form as SᵀXS for the same invertible coordinate change S. The factor det(S) squared therefore cancels in the ratio. Every orthonormal frame lifts to Hermitian observables by the coordinate surjection followed by inverse unitary conjugation.

**Theorem 1.3 (The exact attained range).**

$$\operatorname{ratios}\left(\rho\right)=\operatorname{fixedStateRange}\left(D, c1, c2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_sharp_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set is empty for dimension D below four and equals the singleton {1} in dimension four. Above dimension four every value from zero to the square of c1 times c2 is attained. Here c1 and c2 are the first two absolute pair weights in decreasing order. Each live pair contributes once, and empty slots contribute zero. Whenever D is at least four, there are at least two live pair labels. A live pair of weight zero supplies its own orthonormal zero plane. The block bounds feed the abstract compression range theorem, and the covariance dimension count forces both leading weights to be one in dimension four.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_range_bridge`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_sharp_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.pairing_orthogonal_coordinates`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates](FixedStateWeightedCoordinates.md)
- Dependency: [D5/S3/QuantumBounds/Designs/FourObservableCompression](FourObservableCompression.md)
