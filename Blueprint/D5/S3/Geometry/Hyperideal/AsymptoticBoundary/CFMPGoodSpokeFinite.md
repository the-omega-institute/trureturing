# Actual finite good-spoke incidence and threshold certificate

## Abstract

CFMPGoodSpokeFinite

**Definition 1.1 (Actual face-incidence count).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count actual face slots for which both other edge slots have owners in the continuation set.

**Theorem 1.2 (Good-spoke monotonicity).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Increasing the continuation set cannot decrease the doubled good-ring count.

**Theorem 1.3 (Continuation deletion shrinks the set).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One threshold deletion never adds an owner.

**Theorem 1.4 (Feasible-set preservation).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_preserves_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_preserves_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A subset satisfying the member thresholds survives deletion from any containing set.

**Theorem 1.5 (Fixed-point threshold equivalence).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deletion is a fixed point exactly when all its remaining members satisfy their count threshold.

**Theorem 1.6 (Preservation through finite iteration).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_preserves_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_preserves_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A feasible subset survives any finite number of threshold deletions.

**Theorem 1.7 (Upper count envelope after deletion).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_count_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_count_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A candidate feasible subset cannot have a larger good-incidence count than the current iterated set.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.goodDouble_mono`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_count_mono`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.pruneIter_preserves_feasible`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_eq_iff`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_preserves_feasible`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite.prune_subset`
- Dependency: [D5/S3/Geometry/Hyperideal/ActualCornerTransport](../ActualCornerTransport.md)
