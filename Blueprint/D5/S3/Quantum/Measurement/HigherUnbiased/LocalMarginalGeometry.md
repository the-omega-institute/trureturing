# Exact local marginal geometry of the selected-parent hierarchy

## Abstract

Native complex-matrix commutator mass, conjugate Hilbert-Schmidt cancellation, and exact graph-projection attenuation for contextual unbiased marginal witnesses.

The analytic all-level local-functional upper bound for three measurements in Designolle and Farkas, arXiv:2609.20728v1, uses a doubled conjugate Hilbert-Schmidt pair and a graph projection. This module verifies the actual finite complex-matrix overlap, commutator mass and graph-compression identities, including the precise attenuation two over the number of outcomes. The full local positivity/gluing construction and the uniform separation from physical incompatibility remain in the accompanying independently reviewed written proof and exact certificate.

**Theorem 1.1 (The projection sandwich determines the overlap trace).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.trace_projection_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.trace_projection_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic trace and idempotence identify the two-factor trace with the trace of the prescribed sandwich, and unit trace gives the overlap scalar.

**Theorem 1.2 (Actual mutually unbiased projection commutator Gram trace).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.commutator_gram_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.commutator_gram_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the true conjugate-transpose commutator Gram. The four products reduce through the two sandwich relations and idempotence, giving twice the overlap minus twice its square.

**Theorem 1.3 (Normalized Hilbert-Schmidt mass of the actual half-commutator).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.halfCommutatorMass_mum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.halfCommutatorMass_mum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal half scaling and trace normalization by the Hilbert dimension produce the exact mass (n-1)/(2 n cubed).

**Theorem 1.4 (Hermitian/skew-Hermitian conjugate-pair traces cancel).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.conjugate_pair_inner_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.conjugate_pair_inner_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugating the actual Hilbert-Schmidt trace reverses factors and changes its sign. Adding the conjugate copy annihilates this inner product exactly.

**Theorem 1.5 (The actual doubled graph matrix is Hermitian).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each diagonal block is a real multiple of the Hermitian supported projection, and the off-diagonal blocks are equal real multiples.

**Theorem 1.6 (The actual doubled graph matrix is a projection).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_idempotent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_idempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal block matrix multiplication and the scalar cross-coefficient identity reduce the square of the matrix to itself.

**Theorem 1.7 (First-copy compression of the actual graph Gram).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_gram_compression`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_gram_compression` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Since the doubled graph is Hermitian and idempotent, its Gram is itself and the first-copy block is exactly the attenuation scalar times the supported projection.

**Theorem 1.8 (Graph attenuation holds on the actual supported vector matrices).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_supported_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_supported_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a matrix of vectors supported by the original projection, conjugate and compress the graph Gram; their full pairwise Gram scales by the exact attenuation.

**Theorem 1.9 (The literal outcome-number graph is Hermitian idempotent with exact Gram compression).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.outcomeGraphProjection_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.outcomeGraphProjection_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least two, attenuation two over n lies in the unit interval. The real square-root cross coefficient satisfies the required quadratic relation, making the specified doubled graph a true projection.

**Theorem 1.10 (The literal reference cyclic overlap has the exact imaginary square).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.referenceBargmann_im_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.referenceBargmann_im_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Square the positive radical coordinate and divide by the fourth power of the outcome count.

**Theorem 1.11 (Actual MUM half-commutator attenuation equals reference imaginary square).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.attenuated_mum_matches_reference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.attenuated_mum_matches_reference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real attenuation two over n cancels the factor two in the exact Hilbert-Schmidt mass, matching the reference selected triple's cyclic-overlap imaginary square.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.attenuated_mum_matches_reference`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.commutator_gram_trace`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.conjugate_pair_inner_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_gram_compression`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_hermitian`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_idempotent`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.graphProjection_supported_gram`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.halfCommutatorMass_mum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.outcomeGraphProjection_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.referenceBargmann_im_sq`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.trace_projection_overlap`
