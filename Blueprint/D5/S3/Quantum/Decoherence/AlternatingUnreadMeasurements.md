# Alternating Rank-One Unread Measurements

## Abstract

Positive overlap components govern alternating rank-one unread measurements.

The finite index type $I$ is Lean's coordinate type. $M_{I}$ is the space of complex matrices on those labels, and $\operatorname{U}\left(I\right)$ is its unitary group. $\operatorname{Diag}\left(x\right)$ forms a diagonal matrix and $\operatorname{diag}\left(X\right)$ extracts a diagonal vector. The first pinching is $E(X) = \operatorname{Diag}\left(\operatorname{diag}\left(X\right)\right)$. The map $F_{U}(X) = U^{*} \cdot E(U \cdot X \cdot U^{*}) \cdot U$ gives the second pinching for unitary U. The pair map $T_{U} = F_{U} \circ E$ is Lean's pairReadout. Powers of the pair map denote function iteration.

The overlap $B(U)$ has second-basis rows and first-basis columns, with $B(U)_{ji} = \left|U_{ji}\right|^{2}$. The return matrix $G(U)$ is $B(U)^{\mathrm{T}} \cdot B(U)$. Lean's transitionMatrix gives the real overlap. The coordinate identities use its entrywise complex cast and the resulting Gram matrix. In the spectral estimates both matrices act on real vectors.

The vertices $\operatorname{Sum}\left(I, I\right)$ are the disjoint column and row copies of $I$. A positive overlap joins its column to its row, and $a \sim b$ is Lean's SameComponent for that graph. $I_{a}$ and $J_{a}$ are the column and row sets of the component containing $a$. Write $i_{\mathrm{col}}$ for the column copy of $i$. The first-basis component projector $P_{a}$ is the diagonal indicator of $I_{a}$. The component mass $\mu_{a}(X)$ is $\sum_{i \in I_{a}} X_{ii}$.

Lean's componentReadout is $\pi_{U}(X) = \operatorname{Diag}\left(i \mapsto \frac{\mu_{i_{\mathrm{col}}}(X)}{\left|I_{i_{\mathrm{col}}}\right|}\right)$. For unitary U, each graph component has a common projector, so the readout sums the projectors weighted by the corresponding component trace divided by the component size.

The rate $s(U)$ is Lean's subunitSingularValue, the square root of the largest Gram eigenvalue strictly below one, with zero for an empty list. $\operatorname{Centered}\left(B(U), x\right)$ means that the real vector has zero coordinates along all unit Gram modes in an orthonormal eigenbasis. The squared Euclidean norm is Lean's energy, and IsLeast asserts membership and minimality in the displayed set.

**Theorem 1.1 (Pair powers at the second-basis endpoint).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in M_{I}, \forall X \in M_{I}, \forall n \in \mathbb{N}, T_{U}^{n + 1}(X) = U^{*} \cdot \operatorname{Diag}\left(B(U) \cdot G(U)^{n} \cdot \operatorname{diag}\left(X\right)\right) \cdot U$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_readout_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first pinching extracts the diagonal. Each completed return contributes a Gram factor. The final overlap gives second-basis weights, and the diagonal is expressed back in first-basis coordinates. The identity holds for arbitrary complex U.

**Theorem 1.2 (Return powers in first-basis coordinates).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in M_{I}, \forall X \in M_{I}, \forall n \in \mathbb{N}, \operatorname{diag}\left(T_{U}^{n}(X)\right) = G(U)^{n} \cdot \operatorname{diag}\left(X\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.first_basis_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the first-basis diagonal completes the final Gram factor at positive times. At zero time the Gram power acts as the identity. The identity holds for arbitrary complex U.

**Theorem 1.3 (Fixed operators have one coefficient per component).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, (T_{U}(X) = X) \Leftrightarrow (\exists f \in \left(\operatorname{Sum}\left(I, I\right) \to \mathbb{C}\right), (\forall a \in \operatorname{Sum}\left(I, I\right), \forall b \in \operatorname{Sum}\left(I, I\right), a \sim b \Rightarrow f(a) = f(b)) \land (X = \operatorname{Diag}\left(i \mapsto f(i_{\mathrm{col}})\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed operator has a diagonal fixed by the Gram matrix. Expanding the rowwise squared deviations of its real and imaginary parts gives equality along positive edges and hence along paths. Conversely, the two diagonals intertwine with U when they share a coefficient on each positive edge.

**Theorem 1.4 (Every component is balanced).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall a \in \operatorname{Sum}\left(I, I\right), \left|I_{a}\right| = \left|J_{a}\right|$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the overlap entries in a component first by rows and then by columns. Every row and column within the component has its full mass there.

**Theorem 1.5 (Uniform component averages preserve the component masses).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, \forall Y \in M_{I}, (Y = \pi_{U}(X)) \Leftrightarrow ((T_{U}(Y) = Y) \land (\forall i \in I, \mu_{i_{\mathrm{col}}}(Y) = \mu_{i_{\mathrm{col}}}(X)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each diagonal coefficient is the corresponding component mass divided by the number of its first-basis labels. This is the unique fixed operator with those masses.

**Theorem 1.6 (Sharp rates after removing every unit mode).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall n \in \mathbb{N}, ((0 \le s(U)) \land (s(U) < 1)) \land ((\operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall x \in \mathbb{R}^{I}, \operatorname{Centered}\left(B(U), x\right) \Rightarrow \left\lVert B(U) \cdot G(U)^{n} \cdot x \right\rVert^{2} \le c \cdot \left\lVert x \right\rVert^{2})\}, s(U)^{4 \cdot n + 2}\right)) \land (\operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall x \in \mathbb{R}^{I}, \operatorname{Centered}\left(B(U), x\right) \Rightarrow \left\lVert G(U)^{n + 1} \cdot x \right\rVert^{2} \le c \cdot \left\lVert x \right\rVert^{2})\}, s(U)^{4 \cdot \left(n + 1\right)}\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.sharp_coordinate_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive time r = n + 1, the two squared rates have exponents 4r − 2 at the second-basis endpoint and 4r after the final first-basis readout. Their square roots have exponents 2r − 1 and 2r, respectively. An eigenvector for the largest positive subunit eigenvalue realizes the estimate. Kayalar and Weinert give the general two-projection norm formula in Error bounds for the method of alternating projections (DOI 10.1007/BF02551235).

**Theorem 1.7 (Component projectors are common to both bases).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall a \in \operatorname{Sum}\left(I, I\right), \forall X \in M_{I}, (U \cdot P_{a} \cdot U^{*} = \operatorname{Diag}\left(1_{J_{a}}\right)) \land (\operatorname{Tr}\left(P_{a} \cdot X\right) = \mu_{a}(X))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_projector_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indicator diagonal in the first basis transports under conjugation by U to the indicator diagonal of the second-basis row set. Its trace pairing gives the component mass.

**Theorem 1.8 (Every pair preserves component traces).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, \forall a \in \operatorname{Sum}\left(I, I\right), \forall n \in \mathbb{N}, \mu_{a}(T_{U}^{n}(X)) = \mu_{a}(X)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_mass_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each basis the projector is diagonal. Its trace pairing is unchanged when that basis's pinching discards off-diagonal entries.

**Theorem 1.9 (The residual is Hilbert–Schmidt orthogonal to the fixed space).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, \forall Y \in M_{I}, T_{U}(Y) = Y \Rightarrow \operatorname{Tr}\left(Y^{*} \cdot \left(X - \pi_{U}(X)\right)\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed matrix is diagonal and constant on each component. Its Hilbert–Schmidt pairing with the centered input is a sum of residual component masses, all of which vanish.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_balance`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_mass_invariant`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_projector_coordinates`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_orthogonal`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_unique`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.first_basis_return`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_fixed_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_readout_power`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.sharp_coordinate_rates`
- Dependency: [D5/S3/Quantum/Decoherence/ProjectedUnistochasticDynamics](ProjectedUnistochasticDynamics.md)
