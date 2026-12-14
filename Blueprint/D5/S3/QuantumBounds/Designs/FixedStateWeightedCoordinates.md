# Weighted Coordinates at a Fixed Density State

## Abstract

A diagonal density matrix resolves the covariance into a real diagonal hyperplane and an orthogonal plane for each pair of positive total weight.

**Theorem 1.1 (Hermitian lifts).**

$$\forall x, \exists A, \operatorname{coordinates}\left(A\right)=x$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divide each supported diagonal coordinate by the square root of its weight. The hyperplane condition makes the lifted diagonal have mean zero. On each live pair divide the real and imaginary coordinates by the square root of the total weight and fill the reverse entry with the conjugate. Set all absent entries to zero.

**Theorem 1.2 (Covariance and oriented areas).**

$$\begin{aligned}\operatorname{Re}\left(z\right)=\operatorname{inner}\left(x_{diag}, y_{diag}\right)+\operatorname{inner}\left(x_{re}, y_{re}\right)+\operatorname{inner}\left(x_{im}, y_{im}\right)\\\operatorname{Im}\left(z\right)=\sum_{i<j} \frac{\operatorname{p}\left(j\right)-\operatorname{p}\left(i\right)}{\operatorname{p}\left(i\right)+\operatorname{p}\left(j\right)}(\operatorname{xRe}\left(i, j\right)\operatorname{yIm}\left(i, j\right)-\operatorname{xIm}\left(i, j\right)\operatorname{yRe}\left(i, j\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.pairing_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write x and y for the coordinates of two Hermitian matrices, and z for their centered trace pairing at the diagonal density matrix. The subscripts diag, re and im denote the three coordinate components. Pair the two orders of each off-diagonal entry in the trace. Their sum of weights gives the covariance and their signed difference gives the alternating coefficient. Each displayed pair is taken once, with i less than j and positive total weight.

**Theorem 1.3 (The zero-variance kernel).**

$$\operatorname{coordinates}\left(A\right)=0 \Leftrightarrow \operatorname{Re}\left(\operatorname{pairing}\left(\rho, A, A\right)\right)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_covariance_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variance is the sum of three squared norms, so it vanishes exactly when all three coordinate components vanish.

**Theorem 1.4 (Dimension from matrix rank).**

$$\operatorname{dim}\left(\operatorname{Coordinates}\left(p\right)\right)=r(2d-r)-1$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinate_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here d is the matrix size and r is the rank of the density matrix. The diagonal functional has a nonzero coefficient vector and gives dimension r minus one. The live pairs are all unordered pairs of distinct indices with the all-zero pairs removed. Each contributes two real coordinates.

**Theorem 1.5 (Transport to an eigenbasis).**

$$\begin{aligned}rhoDiag=\operatorname{phi}\left(\rho\right)\\\operatorname{Hermitian}\left(\operatorname{phi}\left(A\right)\right) \Leftrightarrow \operatorname{Hermitian}\left(A\right)\\\operatorname{pairing}\left(rhoDiag, \operatorname{phi}\left(A\right), \operatorname{phi}\left(B\right)\right)=\operatorname{pairing}\left(\rho, A, B\right)\\\operatorname{dim}\left(\operatorname{Coordinates}\left(p\right)\right)=r(2d-r)-1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.eigenbasis_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every density matrix admits this unitary change of basis. Here phi is conjugation by the adjoint of the eigenvector unitary and rhoDiag is the diagonal density matrix. Cyclicity of trace preserves the expectation and the whole centered pairing. The Hermitian lifts transport back by the inverse conjugation, and r in the dimension formula is the rank of the original density matrix.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinate_finrank`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_covariance_kernel`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_surjective`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.eigenbasis_transport`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.pairing_coordinates`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateObservableGram](FixedStateObservableGram.md)
