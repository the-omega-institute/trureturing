# When two projective cuts have a single-cut readout

## Abstract

Composition of unread projective cuts

An unread projective cut sums the compressions by its port projectors. The coordinate and Walsh experiment and the classification are posed in https://github.com/the-omega-institute/trureturing-requests/issues/1389.

**Theorem 1.1 (The coordinate projectors preserve the diagonal).**

$$\operatorname{unread}\left(E, X\right) = \operatorname{diag}\left(\operatorname{diagonalEntries}\left(X\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.coordinate_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The i-th coordinate projector is the matrix unit Eᵢᵢ. A compression by it keeps only Xᵢᵢ at position (i,i). Summing over i yields the diagonal of X.

**Theorem 1.2 (A flat basis gives the scalar channel and optimal Kraus count).**

$$\left(\operatorname{positiveDimension}\left(d\right) \land \operatorname{flatUnitaryOfDimension}\left(W, d\right)\right) \Rightarrow \left(\left(\left(\forall X \in \operatorname{squareMatrices}\left(d\right),\; \operatorname{F}\left(X\right) = \frac{\operatorname{tr}\left(X\right)}{d} \cdot I\right) \land \left(\operatorname{Choi}\left(F\right) = \frac{1}{d} \cdot I \land \operatorname{rank}\left(\operatorname{Choi}\left(F\right)\right) = d^{2}\right)\right) \land \operatorname{minimumKrausCount}\left(F\right) = d^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.flat_channel_and_kraus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be the positive dimension and let the unitary W have entry modulus squared 1/d. The j-th projector is the ray of its j-th column. Take F to be that cut after the coordinate cut. Each such projector compresses the remaining diagonal by tr(X)/d, and the projectors sum to I. Applying F to matrix units gives the Choi matrix I/d on the ordered pairs of coordinate labels. The d² branches indexed by (i,j) have operators QⱼEᵢᵢ and give a Kraus expansion. The existing Choi formula for an arbitrary finite Kraus representation is a sum of rank-at-most-one outer products of vectorized operators. Its rank therefore forces at least d² operators.

**Theorem 1.3 (The coordinate and eight-mode Walsh experiment).**

$$\left(\forall X \in \operatorname{squareMatrices}\left(8\right),\; \operatorname{WalshChannel}\left(X\right) = \frac{\operatorname{tr}\left(X\right)}{8} \cdot I\right) \land \left(\operatorname{Choi}\left(\mathit{WalshChannel}\right) = \frac{1}{8} \cdot I \land \operatorname{rank}\left(\operatorname{Choi}\left(\mathit{WalshChannel}\right)\right) = 8^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.walsh_eight_channel_and_choi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized Walsh entries have squared modulus 1/8. The resulting composition has Choi rank 64. For Bᵢⱼ = QⱼEᵢᵢ, the trace of Bᵢⱼ†Bₖₗ is 1/8 when (i,j) = (k,l) and zero otherwise. Summing the Walsh columns uses unitarity and separates distinct columns. These inner products make all 64 branches nonzero.

**Theorem 1.4 (A flat composite in dimension above one cannot be a single cut).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.flat_not_single_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.flat_not_single_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every projective measurement has a nonzero port in positive dimension. A normalized ray in that port is fixed by its unread cut. The flat composite sends that input to I/d, of rank d, whereas the ray has rank one.

**Theorem 1.5 (Pure rays within one port).**

$$\left(\operatorname{selfAdjoint}\left(\operatorname{R}\left(r\right)\right) \land \left(\operatorname{R}\left(r\right) \cdot \operatorname{R}\left(r\right) = \operatorname{R}\left(r\right) \land \operatorname{otherPortsLeftAnnihilate}\left(R, r\right)\right)\right) \Rightarrow \operatorname{unread}\left(R, \operatorname{ray}\left(\operatorname{applyToVector}\left(\operatorname{R}\left(r\right), w\right)\right)\right) = \operatorname{ray}\left(\operatorname{applyToVector}\left(\operatorname{R}\left(r\right), w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.ray_of_port` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take v in the range of the selected port Rᵣ. Only Rᵣ must be a self-adjoint idempotent. The hypothesis RⱼRᵣ = 0 for j ≠ r kills every other term on the left. The selected term then reproduces the ray by self-adjointness and idempotence.

**Theorem 1.6 (Fixed normalized rays force commutation).**

$$\left(\left(\operatorname{projectiveMeasurement}\left(P\right) \land \operatorname{projectiveMeasurement}\left(Q\right)\right) \land \left(\operatorname{sumsToIdentity}\left(R\right) \land \operatorname{fixesNormalizedPortRays}\left(Q, P, R\right)\right)\right) \Rightarrow \left(\forall i \in I,\; \forall j \in J,\; \operatorname{P}\left(i\right) \cdot \operatorname{Q}\left(j\right) = \operatorname{Q}\left(j\right) \cdot \operatorname{P}\left(i\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.commute_if_normalized_port_rays_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family R only needs to sum to the identity. Assume the composite fixes every trace-one ray in each range of R. A nonzero vector in such a range can be rescaled to trace one. Since the two unread maps are orthogonal projections in Hilbert–Schmidt space, a matrix fixed by their product is fixed by each projection. Each Pᵢ and Qⱼ then preserves the line of the original vector. Their products agree on these lines and hence on all vectors by the sum of R.

**Theorem 1.7 (Single-cut realizability).**

$$\left(\operatorname{projectiveMeasurement}\left(P\right) \land \operatorname{projectiveMeasurement}\left(Q\right)\right) \Rightarrow \left(\operatorname{existsRealizingCutOnDensityStates}\left(P, Q\right) \Leftrightarrow \left(\forall i \in I,\; \forall j \in J,\; \operatorname{P}\left(i\right) \cdot \operatorname{Q}\left(j\right) = \operatorname{Q}\left(j\right) \cdot \operatorname{P}\left(i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_cut_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A realizing cut fixes the normalized rays of its own port ranges. The preceding criterion gives pairwise commutation. Conversely, the products PᵢQⱼ of commuting projectors form a complete measurement and give the same unread map.

**Theorem 1.8 (Equality of canonical quantum channels).**

$$\left(\operatorname{projectiveMeasurement}\left(P\right) \land \operatorname{projectiveMeasurement}\left(Q\right)\right) \Rightarrow \left(\operatorname{existsRealizingQuantumChannel}\left(P, Q\right) \Leftrightarrow \left(\forall i \in I,\; \forall j \in J,\; \operatorname{P}\left(i\right) \cdot \operatorname{Q}\left(j\right) = \operatorname{Q}\left(j\right) \cdot \operatorname{P}\left(i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_quantum_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete port family supplies finite Kraus operators for a completely positive trace-preserving map. Its action is the same sum of compressions on every matrix. Equality of these canonical channels gives equality on density states. Commuting projectors supply the realizing channel through their product family.

**Theorem 1.9 (The nonzero product ports).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero products contribute nothing to completeness or to the unread map. The restriction to the nonzero products is still a complete projective measurement.

**Theorem 1.10 (Classification of a fixed realizing measurement).**

$$\left(\left(\operatorname{projectiveMeasurement}\left(P\right) \land \operatorname{projectiveMeasurement}\left(Q\right)\right) \land \operatorname{projectiveMeasurement}\left(R\right)\right) \Rightarrow \left(\operatorname{realizesOnDensityStates}\left(R, P, Q\right) \Leftrightarrow \left(\left(\forall i \in I,\; \forall j \in J,\; \operatorname{P}\left(i\right) \cdot \operatorname{Q}\left(j\right) = \operatorname{Q}\left(j\right) \cdot \operatorname{P}\left(i\right)\right) \land \operatorname{matchingNonzeroPorts}\left(R, P, Q\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.every_realizing_port` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed projective family R realizes the composition exactly when P and Q commute and the nonzero ports of R correspond bijectively to the nonzero products PᵢQⱼ, with equality of matched projectors. On the range of one family’s port, each projector of the other family sends every vector to a scalar multiple of itself. Linearity makes the scalar constant across that range, and idempotence gives zero or one. Applying the argument in both directions gives the matching. In the reverse direction the matching reindexes the sum of compressions and zero ports drop out.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.commute_if_normalized_port_rays_fixed`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.coordinate_cut`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.every_realizing_port`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.flat_channel_and_kraus`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.flat_not_single_cut`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.ray_of_port`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_cut_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_quantum_channel_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.walsh_eight_channel_and_choi`
- Dependency: [D5/S3/Observer/Conditioning/UnreadStateOrthogonalProjection](../../../Observer/Conditioning/UnreadStateOrthogonalProjection.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../../Foundation/FiniteKrausChannel.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../../Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination](FlatBasisDephasingDiscrimination.md)
