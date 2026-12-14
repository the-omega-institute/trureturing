# Four-Observable Compression at a Fixed Density State

## Abstract

Four-observable determinant ratios at a fixed density state through orthogonal skew compression.

Let I be the finite linearly ordered matrix index set and F the four indices in the frame domain. Density(I) consists of positive semidefinite trace-one matrices and Mat(I,C) consists of complex square matrices on I. G and W are the entrywise real and imaginary parts of the trace pairing Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. G > 0 means positive definiteness. Unitary denotes the unitary group of the indicated matrix algebra. Write n for the cardinality of I, r for the rank of the state matrix, and D for r(2n−r)−1.

For normalized weights p, Space(p) is the orthogonal covariance coordinate space and x maps Hermitian matrices to their centered coordinates in it. A frame is a linear isometry from the real Euclidean space on F. The signed skew map T on the pair coordinates has coefficient (p(j)−p(i))/(p(i)+p(j)) on the pair i < j of positive total weight.

**Theorem 1.1 (The alternating form in orthogonal coordinates).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\\forall A,B\in \operatorname{Mat}\left(I, \mathbb{C}\right), \operatorname{Hermitian}\left(A\right)\land \operatorname{Hermitian}\left(B\right)\implies\\\operatorname{Re}\left(\operatorname{pairing}\left(\operatorname{diag}\left(p\right), A, B\right)\right)=\operatorname{inner}\left(\operatorname{x}\left(A\right), \operatorname{x}\left(B\right)\right)\land\\\operatorname{Im}\left(\operatorname{pairing}\left(\operatorname{diag}\left(p\right), A, B\right)\right)=\operatorname{inner}\left(\operatorname{x}\left(A\right), T_{p}(\operatorname{x}\left(B\right))\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.pairing_orthogonal_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a diagonal density matrix, x and y are the weighted covariance coordinates of two Hermitian matrices and z is their centered trace pairing. The diagonal and both off-diagonal lists use the real orthogonal-sum inner product. On a pair with signed coefficient w, T sends (u,v) to (wv,−wu). The compression convention places T on the column argument, so its entries have the same orientation as the imaginary part of the trace pairing.

**Theorem 1.2 (Reduction of the attained ratio set to four-frame determinants).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\exists p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\land\\\exists U\in \operatorname{Unitary}\left(\operatorname{Mat}\left(I, \mathbb{C}\right)\right), \operatorname{diag}\left(p\right)=U^{*}\rho U\land\\\operatorname{dim}\left(\operatorname{Space}\left(p\right)\right)=r(2n-r)-1\land\\\{t\in \mathbb{R}\mid \exists A:F\to \operatorname{Mat}\left(I, \mathbb{C}\right), (\forall k\in F, \operatorname{Hermitian}\left(\operatorname{A}\left(k\right)\right))\land \operatorname{G}\left(\rho, A\right)>0\land \frac{\operatorname{det}\left(\operatorname{W}\left(\rho, A\right)\right)}{\operatorname{det}\left(\operatorname{G}\left(\rho, A\right)\right)}=t\}=\\\{\operatorname{det}\left(Q^{*}T_{p}Q\right)\mid Q\in \operatorname{Frame}\left(\operatorname{Space}\left(p\right)\right)\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_range_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed density matrix, a unitary eigenbasis supplies the diagonal weights and leaves both Gram matrices invariant. The real dimension is r(2d−r)−1, where r is the density rank and d is the matrix size. A positive-definite covariance matrix makes the four-column coordinate map injective. Gram–Schmidt on its image writes the matrix of each pulled-back form as SᵀXS for the same invertible coordinate change S. The factor det(S) squared therefore cancels in the ratio. Every orthonormal frame lifts to Hermitian observables by the coordinate surjection followed by inverse unitary conjugation.

**Theorem 1.3 (The exact attained range).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\exists p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\land\\\exists U\in \operatorname{Unitary}\left(\operatorname{Mat}\left(I, \mathbb{C}\right)\right), \operatorname{diag}\left(p\right)=U^{*}\rho U\land\\\{t\in \mathbb{R}\mid \exists A:F\to \operatorname{Mat}\left(I, \mathbb{C}\right), (\forall k\in F, \operatorname{Hermitian}\left(\operatorname{A}\left(k\right)\right))\land \operatorname{G}\left(\rho, A\right)>0\land \frac{\operatorname{det}\left(\operatorname{W}\left(\rho, A\right)\right)}{\operatorname{det}\left(\operatorname{G}\left(\rho, A\right)\right)}=t\}=\begin{cases}\emptyset&D<4\\\{1\}&D=4\\{}[0,c_{1}^{2}c_{2}^{2}]&D>4\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_sharp_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set is empty for dimension D below four and equals the singleton {1} in dimension four. Above dimension four every value from zero to the square of the product c1c2 is attained. Here c1 and c2 are the first two absolute pair weights in decreasing order. Each live pair contributes once, and empty slots contribute zero. Whenever D is at least four, there are at least two live pair labels. A live pair of weight zero supplies its own orthonormal zero plane. The block bounds feed the abstract compression range theorem, and the covariance dimension count forces both leading weights to be one in dimension four.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_range_bridge`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.fixed_state_sharp_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservable.pairing_orthogonal_coordinates`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates](FixedStateWeightedCoordinates.md)
- Dependency: [D5/S3/QuantumBounds/Designs/FourObservableCompression](FourObservableCompression.md)
