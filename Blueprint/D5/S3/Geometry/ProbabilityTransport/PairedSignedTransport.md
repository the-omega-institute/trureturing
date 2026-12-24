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

Suppose both coordinates of the coupling lie in [0,A] almost everywhere and their distance is at most Aε. For the same test f on both sides, if f is integrable under each marginal and L-Lipschitz on [0,A], the paired discrepancy is at most LAε times the P-integral of |h|. This follows by bounding |f(x) − f(y)| on the coupling and taking the first marginal.

For normalized windows with positive original masses, multiply the signed integral and each of the two part integrals by that window's own original mass. The extension criterion uses the resulting target part masses and the target complement mass. The weighted test contribution from the complement requires a further bound.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/PairedSignedTransport.exists_paired_signed_transport`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CompactSignedProfileTransfer](CompactSignedProfileTransfer.md)
