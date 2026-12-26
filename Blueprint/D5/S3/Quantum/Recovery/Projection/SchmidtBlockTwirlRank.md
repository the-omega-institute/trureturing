# Exact finite Schmidt-block order constant, explicit extremizer and ancillary dimension profile

## Abstract

Native finite scalar and dependent-coordinate quadratic-form theorems. The group-representation attachment and the trace-norm minimax formula are written mathematics, not statements of these Lean declarations.

**Theorem 1.1 (Weighted complex amplitude inequality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive amplitudes a_i and weights d_i, bounds squared norm of the weighted complex sum by the sum of d_i times the weighted squared norms.

**Theorem 1.2 (Sharp weighted amplitude witness).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real-valued witness with coordinates d_i/a_i attains the bound for positive amplitudes and dimensions.

**Theorem 1.3 (Exact optimal amplitude constant).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty finite support with positive amplitudes and dimensions, all complex inputs satisfy the bound with constant C exactly when C is at least the sum of the dimensions.

**Theorem 1.4 (Worst loss from average overlap).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.average_overlap_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.average_overlap_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the overlap sum is at most the cardinality times the reciprocal of R, one support element has complementary loss at least one minus that reciprocal.

**Theorem 1.5 (Ancillary rank monotonicity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite rank profile formed by the sum of d_i times min(d_i,m_i k) is monotone in reference dimension k.

**Theorem 1.6 (Exact ancillary rank saturation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_saturated`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_saturated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive dimensions on the finite support, the profile equals the sum of squared dimensions exactly when each multiplicity-reference dimension is at least the corresponding dimension.

**Theorem 1.7 (Nonnegative twirled block form).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockQ_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockQ_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal diagonal block quadratic form is nonnegative for all dependent complex block coordinates.

**Theorem 1.8 (Pure form bounded by twirled block form).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive amplitudes and dimensions, the squared pure amplitude is bounded by the literal diagonal twirled form times the sum of the block dimensions.

**Theorem 1.9 (Sparse witness pure evaluation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_P`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_P` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The distinguished-coordinate sparse vector with entries d_i/a_i gives pure quadratic form exactly the square of the sum of the dimensions.

**Theorem 1.10 (Sparse witness twirled evaluation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_Q`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_Q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same sparse vector gives the twirled quadratic form exactly the sum of the dimensions.

**Theorem 1.11 (Exact literal Schmidt-block order constant).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonempty finite support with positive amplitudes and dimensions, the universal quadratic-form comparison holds exactly when its real coefficient is at least the sum of the dimensions.

**Theorem 1.12 (Exact trace of diagonal blocks).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under positive block dimensions the sum of all diagonal entries equals the original sum of squared amplitudes.

**Theorem 1.13 (Uniform twirled support form).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.uniform_blockQ`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.uniform_blockQ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every diagonal block entry is 1/R, its quadratic form is exactly the total squared coordinate norm divided by R.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.average_overlap_loss`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockQ_nonneg`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_P`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_Q`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_trace`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_mono`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_saturated`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.uniform_blockQ`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_attained`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_upper`
