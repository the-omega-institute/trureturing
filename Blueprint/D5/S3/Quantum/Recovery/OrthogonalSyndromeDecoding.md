# OrthogonalSyndromeDecoding

## Abstract

Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.

For repeated independent Pauli errors with perfect syndrome extraction and a prescribed correction each round, the conditional logical channel has character coefficients equal to products of the per-syndrome coefficients. Their vector is the smallest exact decoder state for reconstructing that channel at a known round. The Czartowski and Binder Library entry gives the proof and distinguishes this requirement from choosing a final correction.

For stationary positive biases in a repetition code, the rational rank of their log ratios controls the growth of the exact state count and its entropy. A homogeneous three-bit code requires a single syndrome count. A calibrated time-varying example requires all binary patterns of nonzero syndromes. With access to the retained state, the conditional entropy of the discarded history is the raw history entropy minus the retained state's entropy.

For adaptive correction that is exact on every product input in the given code and bath support, each recovered branch acts as logical identity tensored with a bath operation. A correlated initialization preserves its logical marginal on every branch precisely when all resulting bath effects give the same conditional logical state.

For a two-dimensional bath, one nonscalar history effect forces every branch-preserved initialization to be separable. With scalar effects, even a maximally entangled pair can satisfy branch-wise preservation. The Acharya, Mandayam and Ng Library entry gives the proof and the scalar-compression criterion for pure states in larger baths.

A classical bath can keep one pair of local rotation rates across every correction interval. In a three-bit repetition code, two such baths have identical uninterrupted physical channels at all times and final-only error one quarter. A midpoint syndrome measurement gives logical errors eleven thirty-seconds and three thirty-seconds under the same perfect majority recovery.

Any prescribed finite order of bath moments can agree in the two models. Two controlled probes with unequal site exposures determine the additional expectation for the midpoint comparison. The Li Library entry gives the exact proof and the corresponding characteristic-function criterion for longer schedules.

**Theorem 1.1 (decoding syndrome block).**

Lean statement: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.decoding_syndrome_block`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.decoding_syndrome_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.

**Theorem 1.2 (orthogonal syndrome recovery).**

Lean statement: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.orthogonal_syndrome_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.orthogonal_syndrome_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.

**Theorem 1.3 (syndrome transport orthogonal).**

Lean statement: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.syndrome_transport_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.syndrome_transport_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.decoding_syndrome_block`
- Truth anchor: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.orthogonal_syndrome_recovery`
- Truth anchor: `D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.syndrome_transport_orthogonal`
