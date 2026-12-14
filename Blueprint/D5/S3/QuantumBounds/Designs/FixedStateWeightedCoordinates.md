# Weighted Coordinates at a Fixed Density State

## Abstract

A diagonal density matrix resolves the covariance into a real diagonal hyperplane and an orthogonal plane for each pair of positive total weight.

Let I be the finite linearly ordered matrix index set, n its cardinality, and Density(I) the positive semidefinite trace-one matrices on I. Mat(I,C) consists of the complex square matrices on I. Write diag(p) for the diagonal state with weights p. Herm(I) is the real space of Hermitian matrices and Coord(p) is the weighted diagonal hyperplane together with the real and imaginary coordinates of each live pair. The map coord(p,A) takes the coordinates of A at diag(p).

For state matrix ρ, the pairing is Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)). The covariance and alternating forms of a family take the real and imaginary parts of this pairing entry by entry.

**Theorem 1.1 (Hermitian lifts).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\\forall x\in \operatorname{Coord}\left(p\right), \exists A\in \operatorname{Herm}\left(I\right), \operatorname{coord}\left(p, A\right)=x\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divide each supported diagonal coordinate by the square root of its weight. The hyperplane condition makes the lifted diagonal have mean zero. On each live pair divide the real and imaginary coordinates by the square root of the total weight and fill the reverse entry with the conjugate. Set all absent entries to zero.

**Theorem 1.2 (Covariance and oriented areas).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\\forall A,B\in \operatorname{Herm}\left(I\right), x:=\operatorname{coord}\left(p, A\right), y:=\operatorname{coord}\left(p, B\right), z:=\operatorname{pairing}\left(\operatorname{diag}\left(p\right), A, B\right),\\\operatorname{Re}\left(z\right)=\operatorname{inner}\left(x_{diag}, y_{diag}\right)+\operatorname{inner}\left(x_{re}, y_{re}\right)+\operatorname{inner}\left(x_{im}, y_{im}\right)\land\\\operatorname{Im}\left(z\right)=\sum_{(i,j)\in \operatorname{Live}\left(p\right)} \frac{\operatorname{p}\left(j\right)-\operatorname{p}\left(i\right)}{\operatorname{p}\left(i\right)+\operatorname{p}\left(j\right)}(x_{re}(i,j)y_{im}(i,j)-x_{im}(i,j)y_{re}(i,j))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.pairing_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write x and y for the coordinates of two Hermitian matrices, and z for their centered trace pairing at the diagonal density matrix. Live(p) is the set of live pairs. The subscripts diag, re and im denote the three coordinate components. Pair the two orders of each off-diagonal entry in the trace. Their sum of weights gives the covariance and their signed difference gives the alternating coefficient. Each displayed pair is taken once, with i less than j and positive total weight.

**Theorem 1.3 (The zero-variance kernel).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\\forall A\in \operatorname{Herm}\left(I\right), (A\in \ker \operatorname{coord}\left(p, \cdot\right)\Leftrightarrow \operatorname{Re}\left(\operatorname{pairing}\left(\operatorname{diag}\left(p\right), A, A\right)\right)=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_covariance_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variance is the sum of three squared norms, so it vanishes exactly when all three coordinate components vanish.

**Theorem 1.4 (Dimension from matrix rank).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\r:=\operatorname{rank}\left(\operatorname{diag}\left(p\right)\right),\\\operatorname{dim}\left(\operatorname{Coord}\left(p\right)\right)=r(2n-r)-1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinate_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here d is the matrix size and r is the rank of the density matrix. The diagonal functional has a nonzero coefficient vector and gives dimension r minus one. The live pairs are all unordered pairs of distinct indices with the all-zero pairs removed. Each contributes two real coordinates.

**Theorem 1.5 (Transport to an eigenbasis).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\exists p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\land\\\exists U\in \operatorname{Unitary}\left(\operatorname{Mat}\left(I, \mathbb{C}\right)\right), \operatorname{diag}\left(p\right)=U^{*}\rho U\land\\(\forall A\in \operatorname{Mat}\left(I, \mathbb{C}\right), \operatorname{Hermitian}\left(U^{*}A U\right)\Leftrightarrow \operatorname{Hermitian}\left(A\right))\land\\(\forall A,B\in \operatorname{Mat}\left(I, \mathbb{C}\right), \operatorname{pairing}\left(\operatorname{diag}\left(p\right), U^{*}A U, U^{*}B U\right)=\operatorname{pairing}\left(\rho, A, B\right))\land\\r:=\operatorname{rank}\left(\rho\right), \operatorname{dim}\left(\operatorname{Coord}\left(p\right)\right)=r(2n-r)-1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.eigenbasis_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unitary denotes the unitary group of the indicated matrix algebra. Conjugation by U adjoint takes the state to the diagonal matrix. Cyclicity of trace preserves the expectation and the whole centered pairing. The Hermitian lifts transport back by the inverse conjugation, and r in the dimension formula is the rank of the original density matrix.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinate_finrank`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_covariance_kernel`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.coordinates_surjective`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.eigenbasis_transport`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.pairing_coordinates`
- Dependency: [D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition](../../Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md)
