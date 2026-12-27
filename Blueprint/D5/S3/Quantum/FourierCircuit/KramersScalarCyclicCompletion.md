# Actual scalar eliminant and literal cyclic relative completion

## Abstract

KramersScalarCyclicCompletion

**Theorem 1.1 (Literal cyclic profile preserves mean).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual normalized real mean is invariant under the fixed three-row cyclic permutation.

**Theorem 1.2 (Literal cyclic profile multiplies first mode by omega).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mode`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact native Fourier formula under the actual row relabeling; the sign is the positive third turn.

**Theorem 1.3 (Cyclic physical flatPair invariance).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_flatPair_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_flatPair_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both literal nonconstant complex Fourier norm squares and constant gate are invariant under cyclic relabeling.

**Theorem 1.4 (Actual covariance mode unchanged by cyclic incident relabeling).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covMode`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covMode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two incident real nonconstant modes receive the same unit phase, so their complex covariance is unchanged.

**Theorem 1.5 (Actual real covariance unchanged).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covariance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real component of the protected incident covariance is invariant under this exact relabeling.

**Theorem 1.6 (Actual relative mode moves by omega).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relMode`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relMode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal cyclic shift of the second incident realizes the positive third-turn change in the comparison phase.

**Theorem 1.7 (Actual cubic shape target unchanged).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relativeKappa`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relativeKappa` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fixed means, covariance and intercepts make the shape cubic invariant under the literal cyclic relabeling.

**Theorem 1.8 (Actual complete gate row invariant under cyclic relabeling).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_gateRow`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_gateRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All five actual Laurent gate coefficient profiles are unchanged by a relative cyclic rotation of the second incident.

**Theorem 1.9 (Actual affine row constant invariant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowConstant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowConstant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual constant column is unchanged under the row relabeling.

**Theorem 1.10 (Actual folded affine coefficient invariant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowFolded`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowFolded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shape-dependent folded coefficient is unchanged because both the gate row and shape cubic are invariant.

**Theorem 1.11 (Actual shape score invariant at fixed phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeScore`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeScore` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full sum of five squared affine residuals is unchanged when the second incident is cyclically rotated and the evaluation phase is kept fixed.

**Theorem 1.12 (Actual shape cubic is unit).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_kappa_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_kappa_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected actual relative unit mode and exact cubic formula imply that the shape cubic target is unit under both nonzero covariance assumptions.

**Theorem 1.13 (Actual indexed affine row evaluation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.gate_row_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.gate_row_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The generic scalar gate definition agrees with the literal indexed real row of the protected five-gate interface.

**Theorem 1.14 (Actual zero score exactly both physical relative flatPair conditions).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeScore_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeScore_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the literal actual comparison phase the five affine equations vanish iff both complete physical relative Fourier pairs are flat, not just their means.

**Theorem 1.15 (Actual scalar product over literal cyclic comparisons).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The generic scalar cycle product attaches to three actual cyclic row alignments and their physical gate scores. No unspecified phase is assumed realizable.

**Theorem 1.16 (Actual scalar zero iff a literal cyclic comparison is fully flat).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_zero_iff_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_zero_iff_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two actual strict nonzero-covariance Incident objects, scalar zero is equivalent to at least one of the three actual cyclic alignments satisfying both full relative flatPair conditions. Formalizes the existing-shape realization component of Theorem 11.1, without unrestricted MUB6 claim.

**Theorem 1.17 (Actual scalar invariant under relative cyclic relabeling).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeDelta`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeDelta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual scalar remains the same after rotating the second incident because the fixed shape rows and cubic target remain unchanged.

**Theorem 1.18 (Actual scalar nonnegative).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The generic nonnegative scalar eliminates the actual five physical gate rows on their unit cubic.

**Theorem 1.19 (Actual scalar positivity iff all literal cycles fail).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_iff_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_iff_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict scalar positivity is exactly the failure of complete physical relative flatness in each of the three actual cyclic alignments.

**Theorem 1.20 (Strict actual near-maximal scalar positivity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_near_maximal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_near_maximal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The native radius-three-eighth mean-plane obstruction excludes all literal cyclic alignments, hence makes the actual scalar strictly positive throughout the nonzero-covariance disk. Analytic parameter-space measure-zero consequence is a separate written result.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_kappa_unit`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_nonneg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_iff_cyclic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_pos_near_maximal`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_product`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeDelta_zero_iff_cyclic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.actual_shapeScore_zero_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.gate_row_eval`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covMode`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_covariance`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_flatPair_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_gateRow`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mean`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_mode`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relMode`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_relativeKappa`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowConstant`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_rowFolded`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeDelta`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion.rotate_shapeScore`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion](KramersPhaseRankCriterion.md)
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant](KramersPhaseScalarEliminant.md)
