# Recovering relative orientations from probes

## Abstract

What can every ternary probe reveal about signed clock groups?

A labelled clock belongs to one of three groups and has orientation +1 or −1. Group zero is distinguished. A probe assigns each clock a coefficient −1, 0 or 1. Multiply each coefficient by its clock orientation. If the resulting values vary on any group, the response is zero. Otherwise the response is −1 when some clock in group zero has nonzero coefficient and +1 when none does.

**Theorem 1.1 (Three intrinsic pieces of the partition are identifiable).**

$$R(P) = R(Q) \iff D(P, Q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SignedBlockProbes.signed_partition_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite number of labelled clocks, write R(P) for the function of all ternary probes on partition P. The condition D(P,Q) says that each clock pair belongs to the same group in P exactly when it does in Q, that relative orientations agree within each such pair, and that membership in the distinguished group is identical. Empty groups are allowed.

At a clock i construct a probe supported on its entire group, with coefficients equal to their orientations. It is coherent and has nonzero response. If another partition has the same responses, it cannot put an active and an inactive coefficient in one group. Applying the argument in both directions recovers the relation of belonging to the same group. On each recovered group the same probe compares the two orientations at any pair of clocks. Its response sign decides whether that group is distinguished.

Conversely, an orientation flip applied to a whole group preserves every equality of oriented probe coefficients within it. Labelling the two ordinary groups in the opposite order also preserves the distinctions a probe can read. These symmetries account for every equality of the response functions. For continuous phase measurements an analytic argument is required to obtain the discrete responses from those measurements.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SignedBlockProbes.signed_partition_recovery`
