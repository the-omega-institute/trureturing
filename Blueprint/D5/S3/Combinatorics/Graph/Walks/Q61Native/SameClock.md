# Actual same-clock prefixes on the two-below-angle graph

## Abstract

Actual legal equal-duration prefixes with distinct common-suffix residuals.

At the exact positive square-root-of-two fixture from Theory sections 213.2–213.4, start with the literal zero-entry word E. Recursively choose the legal ten-edge return P below the cut and M at or above it, carrying the true common scalar gain and the integer count of M steps. The interval invariant keeps every phase in the closed return interval. Integer linear independence over sqrt(2) makes the phase sequence injective. Appending physical I returns pads each of the first K phases to duration 12+10K while preserving its phase, so the same legal suffix S gives K+1 pairwise distinct residual payoffs. The theorem does not assume row reachability and does not settle density, approximation rates or unrestricted Questions 6.1–6.2.

**Theorem 1.1 (Actual K+1 prefixes have one physical clock and distinct residuals).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/SameClock.same_clock_prefixes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/SameClock.same_clock_prefixes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural K there is a family indexed by Fin(K+1) of legal A-to-A walks. Every walk has exactly 12+10K physical edges. For each family member, the whole-Bob minimum after appending the common two-edge suffix minus the prefix minimum equals z+d−1+(1−t)/3 for that member's recursively reached phase z. These residuals are pairwise unequal because the phase map is injective. The proof retains true scalar gains and the full three-coordinate row.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/SameClock.same_clock_prefixes`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns](Returns.md)
