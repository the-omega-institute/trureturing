# Convergence of Alternating Unread Measurements

## Abstract

Sharp convergence, physical attainers and finite termination for alternating unread measurements.

For a finite label type $I$, write $M_{I}$ for its complex matrices and $\operatorname{U}\left(I\right)$ for their unitary group. The maps $E$ and $F_{U}$ are the first- and second-basis pinchings, both expressed in first-basis coordinates. The pair map $T_{U} = F_{U} \circ E$ is Lean's pairReadout, and its powers are iterates. The component readout $\pi_{U}(X)$ distributes the trace mass of each positive-support component uniformly over its first-basis labels.

The overlap $B(U)$ has entries $\left|U_{ji}\right|^{2}$. Its largest singular value below one is $s(U)$, with zero when there are no such modes. $\operatorname{Flat}\left(B(U)\right)$ is Lean's FlatComponents. Each full component block has constant entry equal to the reciprocal of its number of columns, with zero entries across blocks.

Lean's hsSquare is the squared Hilbert–Schmidt norm $\left\lVert X \right\rVert_{\mathrm{HS}}^{2} = \Re(\operatorname{Tr}\left(X^{*} \cdot X\right))$. IsLeast asserts membership and minimality in the displayed set. A real vector $x$ gives the first-basis diagonal matrix $\operatorname{Diag}\left(x\right)$ by entrywise inclusion into the complex scalars.

The density states $\mathcal{D}_{I}$ are Lean's DensityState on $I$. They are positive semidefinite and have trace one. $X_{\rho}$ is the ordinary matrix obtained from the state's CStarMatrix value by CStarMatrix.ofMatrix.symm. All statements quantify over finite index types, including the empty type. A positive rate forces a nonempty label type. The density-state quantifier is vacuous in the empty type, and flatness holds there.

**Theorem 1.1 (The component residual contracts in Hilbert–Schmidt norm).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, \forall n \in \mathbb{N}, \left\lVert T_{U}^{n + 1}(X) - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2} \le s(U)^{4 \cdot n + 2} \cdot \left\lVert X - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pair_hilbert_schmidt_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the component average before applying the pair powers. The real and imaginary parts of the residual diagonal have zero component sums. Their squared norms are bounded by the full squared Hilbert–Schmidt norm, and unitary conjugation preserves the output norm.

**Theorem 1.2 (The relative Hilbert–Schmidt bound is sharp).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall n \in \mathbb{N}, (\operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall X \in M_{I}, \left\lVert T_{U}^{n + 1}(X) - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2} \le c \cdot \left\lVert X - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2})\}, s(U)^{4 \cdot n + 2}\right)) \land (\operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall x \in \mathbb{R}^{I}, \left\lVert T_{U}^{n + 1}(\operatorname{Diag}\left(x\right)) - \pi_{U}(\operatorname{Diag}\left(x\right)) \right\rVert_{\mathrm{HS}}^{2} \le c \cdot \left\lVert \operatorname{Diag}\left(x\right) - \pi_{U}(\operatorname{Diag}\left(x\right)) \right\rVert_{\mathrm{HS}}^{2})\}, s(U)^{4 \cdot n + 2}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_pair_hilbert_schmidt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real leading subunit Gram eigenvector yields a diagonal input with zero component average. The squared initial residual is the denominator on both domains.

**Theorem 1.3 (A finite pair count suffices exactly at zero centered rate).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), ((\exists n \in \mathbb{N}, \forall X \in M_{I}, T_{U}^{n + 1}(X) = \pi_{U}(X)) \Leftrightarrow (s(U) = 0)) \land ((\forall X \in M_{I}, T_{U}(X) = \pi_{U}(X)) \Leftrightarrow (s(U) = 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive singular value gives a positive sharp constant for every finite positive pair count. At zero centered rate the first pair gives the limit.

**Theorem 1.4 (Flat support blocks characterize finite convergence).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), ((\exists n \in \mathbb{N}, \forall X \in M_{I}, T_{U}^{n + 1}(X) = \pi_{U}(X)) \Leftrightarrow (\operatorname{Flat}\left(B(U)\right))) \land ((\forall X \in M_{I}, T_{U}(X) = \pi_{U}(X)) \Leftrightarrow (\operatorname{Flat}\left(B(U)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For one pair, compare its second-basis diagonal with the transported component average. Applying both maps to a single diagonal matrix unit recovers the overlap entry and its required common value.

**Theorem 1.5 (Pair powers converge to uniform component averages).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall X \in M_{I}, \lim_{n \to \infty} T_{U}^{n}(X) = \pi_{U}(X)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.tendsto_pair_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index n tends to infinity through the natural numbers. The squared error goes to zero by the geometric bound, giving convergence in Hilbert–Schmidt norm.

**Theorem 1.6 (The pinchings commute exactly for flat overlaps).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), (E \circ F_{U} = F_{U} \circ E) \Leftrightarrow (\operatorname{Flat}\left(B(U)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pinchings_commute_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commuting idempotents have an idempotent product preserving every component trace. Conversely, the orthogonal component projection is self-adjoint for the Hilbert–Schmidt pairing, which reverses the two pinchings.

**Theorem 1.7 (One positive definite density state attains the rate at every positive time).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), 0 < s(U) \Rightarrow \exists \rho \in \mathcal{D}_{I}, (\operatorname{PosDef}\left(X_{\rho}\right)) \land ((E(X_{\rho}) = X_{\rho}) \land ((0 < \left\lVert X_{\rho} - \pi_{U}(X_{\rho}) \right\rVert_{\mathrm{HS}}^{2}) \land (\forall n \in \mathbb{N}, \left\lVert T_{U}^{n + 1}(X_{\rho}) - \pi_{U}(X_{\rho}) \right\rVert_{\mathrm{HS}}^{2} = s(U)^{4 \cdot n + 2} \cdot \left\lVert X_{\rho} - \pi_{U}(X_{\rho}) \right\rVert_{\mathrm{HS}}^{2})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.positive_density_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real leading subunit eigenvector has zero component sums and zero trace. Adding a sufficiently small multiple to the maximally mixed state keeps the entries positive and gives a nonzero residual. The same state gives equality for all positive pair counts.

**Theorem 1.8 (State-dependent finite convergence also forces flatness).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), (\forall \rho \in \mathcal{D}_{I}, \exists n \in \mathbb{N}, T_{U}^{n + 1}(X_{\rho}) = \pi_{U}(X_{\rho})) \Leftrightarrow (\operatorname{Flat}\left(B(U)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_density_pairs_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pair count can depend on the state. When the subunit rate is positive, the positive definite attainer has nonzero error at every finite positive pair count.

**Theorem 1.9 (Time zero depends on the starting domain).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall S \in \operatorname{Set}\left(M_{I}\right), \operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall X \in S, \left\lVert T_{U}^{0}(X) - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2} \le c \cdot \left\lVert X - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2})\}, \operatorname{if} (\exists X \in S, T_{U}(X) \ne X) \operatorname{then} 1 \operatorname{else} 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.time_zero_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At time zero the error is the initial residual itself. A nonfixed input is exactly one with positive squared residual. A domain containing such an input requires constant one. A domain containing only fixed inputs, including the empty domain, has constant zero.

**Theorem 1.10 (The induced norm has the same sharp constant).**

$$\forall I: \mathrm{Type} [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)], \forall U \in \operatorname{U}\left(I\right), \forall n \in \mathbb{N}, \operatorname{IsLeast}\left(\{c \in \mathbb{R} \mid (0 \le c) \land (\forall X \in M_{I}, \left\lVert T_{U}^{n + 1}(X) - \pi_{U}(X) \right\rVert_{\mathrm{HS}}^{2} \le c \cdot \left\lVert X \right\rVert_{\mathrm{HS}}^{2})\}, s(U)^{4 \cdot n + 2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_induced_hilbert_schmidt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the denominator is the squared norm of the entire input. Orthogonality splits that norm into the squared projection and residual norms. A centered diagonal direction has zero projection, so the induced bound is sharp.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_density_pairs_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pair_hilbert_schmidt_bound`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pinchings_commute_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.positive_density_attains`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_induced_hilbert_schmidt`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_pair_hilbert_schmidt`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.tendsto_pair_readout`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.time_zero_rate`
- Dependency: [D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements](AlternatingUnreadMeasurements.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../Foundation/FiniteStateChannel.md)
