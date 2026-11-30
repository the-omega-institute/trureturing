# Sharp retained-spectrum log derivative coefficient

## Abstract

The sharp retained-spectrum comparison for the matrix logarithmic derivative and ordinary Petz recovery.

Fix a positive definite retained reference Q. In an eigenbasis of Q, the derivative of the matrix logarithm multiplies each entry by the logarithmic divided difference. When the two eigenvalues coincide the multiplier is their reciprocal. Multiplying by the two square roots gives the normalized logistic Gram kernel. Its entries on coincident eigenvalues are one, including between different vectors in the same eigenspace.

**Definition 1.1 (Distinct retained log eigenvalues).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.slopes`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.slopes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the set of logarithms of the eigenvalues of Q.

**Definition 1.2 (Logarithmic divided-difference Gram matrix).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.distinctGram`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.distinctGram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Label the entries by distinct log eigenvalues. For distinct positive levels p and q, the entry is √p √q (log p − log q)/(p − q). Each diagonal entry is one.

**Definition 1.3 (Inverse-Gram coefficient).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the real part of the sum of the entries of the inverse Gram applied to the vector of ones.

**Theorem 1.4 (Matrix comparison at the number of distinct levels).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_distinct_slopes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_distinct_slopes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex positive semidefinite Z, Q⁻¹ᐟ² Z Q⁻¹ᐟ² is bounded in Loewner order by m times D log_Q[Z], where m is the number of distinct eigenvalues. In the eigenbasis, the difference is a Schur product of two positive semidefinite matrices.

**Theorem 1.5 (Sharp matrix comparison).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty retained space, c(Q) times D log_Q[Z] dominates Q⁻¹ᐟ² Z Q⁻¹ᐟ² for every positive semidefinite Z. The distinct-level Gram is positive definite by linear independence of the exponentials at distinct log eigenvalues. Its inverse applied to the vector of ones gives the quadratic-form bound, which pulls back to the original labels with multiplicities.

**Theorem 1.6 (Sharp rare-mass comparison).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rareMass_le_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rareMass_le_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty retained space, taking the trace against any positive semidefinite P gives Re Tr(Y) ≤ c(Q) Re Tr(P D log_Q[Z]) for the ordinary Petz rare block coefficient Y.

**Theorem 1.7 (Ambient rank-one attainment).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rank_one_attains_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rank_one_attains_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose one eigenvector per distinct retained level. On those coordinates take the square root of the level for the rare input vector and the inverse-Gram solution for the target vector. For the two resulting outer products the derivative trace pairing is c(Q) and the recovered rare block has trace c(Q)².

**Theorem 1.8 (Least coefficient for rare mass).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty retained space, c(Q) is the least real coefficient valid for every complex positive semidefinite target and rare input.

**Theorem 1.9 (Least coefficient for matrix order).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast_order`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty retained space, c(Q) is the least real coefficient valid in the Loewner inequality for every complex positive semidefinite rare input.

**Theorem 1.10 (Bounds for the sharp coefficient).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty retained space, the coefficient lies between one and the number of distinct eigenvalues. The lower bound follows from a diagonal entry and the upper bound follows from the logistic Gram estimate and leastness.

**Theorem 1.11 (Physical rare-flag probability).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.physical_rare_flag_le_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.physical_rare_flag_le_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For exact marginal matching data on a nonempty retained space, the rare flag of ordinary partial-trace Petz applied to the actual Gibbs marginal has probability at most t c(Q) Re Tr(P D log_Q[S]). The factor t is the same flag weight in the physical reference.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.distinctGram`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_distinct_slopes`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.inverseSqrt_congruence_le_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.optimalConstant_isLeast_order`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.physical_rare_flag_le_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rank_one_attains_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.rareMass_le_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.slopes`
- Dependency: [D5/S3/Analytic/PetzLogisticEvaluation](../../../Analytic/PetzLogisticEvaluation.md)
- Dependency: [D5/S3/Quantum/Divergence/UmegakiRareFlagBKM](../../Divergence/UmegakiRareFlagBKM.md)
- Dependency: [D5/S3/Quantum/Information/ComplementaryCorrelations/AnchorMeasurementBKM](../../Information/ComplementaryCorrelations/AnchorMeasurementBKM.md)
- Dependency: [D5/S3/Quantum/Measurement/DetectorSensorDickeOptimality](../../Measurement/DetectorSensorDickeOptimality.md)
- Dependency: [D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs](MarginalMatchedGibbs.md)
