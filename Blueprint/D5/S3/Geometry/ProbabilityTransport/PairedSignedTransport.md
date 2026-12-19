# Paired test bounds for signed transport

## Abstract

A coupling preserves signed mass and bounds the discrepancy between paired tests.

**Theorem 1.1 (Signed transport with preservation of the mean).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/PairedSignedTransport.exists_paired_signed_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/PairedSignedTransport.exists_paired_signed_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let π couple measures P and Q on measurable carriers X and Y, with P finite. An almost-everywhere measurable real source profile h with |h| ≤ Δ for P-almost every x has one measurable target profile k with the same cap for Q and the same signed integral. The Q-integrals of the positive and negative parts of k are bounded separately by the corresponding P-integrals of h.

For every Q-integrable g, the integral of kg equals the π-integral of h(x)g(y). For every pair f and g integrable under P and Q respectively, the absolute difference between the integrals of hf and kg is bounded by the integral of |h(x)| |f(x) − g(y)| under π. The target profile is independent of the test pair.

Apply bounded nonnegative marginal transport to both signed parts on the same coupling, then subtract the target densities. Each part of their difference is bounded by its corresponding nonnegative density. Subtracting the test integral identities gives the paired bound.

For probability windows with different original masses, multiply the preserved signed integral by each window's own original mass before using the global extension criterion. The weighted test contribution from the complement requires a further bound.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/PairedSignedTransport.exists_paired_signed_transport`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CompactSignedProfileTransfer](CompactSignedProfileTransfer.md)
