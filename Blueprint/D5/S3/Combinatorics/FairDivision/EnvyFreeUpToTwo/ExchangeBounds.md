# Exchanges between supported bundles

## Abstract

Exchanges between supported bundles.

**Theorem 1.1 (Exchanges between supported bundles).**

Lean statement: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds.high_support_oriented`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds.high_support_oriented` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arash Ashuri, Vasilis Gkatzelis, and Alkmini Sgouritsa (2025). *EF2X Exists for Four Agents*. URL: <https://arxiv.org/abs/2412.00254v2>.

*Commentary.*

Assume no complete EF2X allocation exists and that each agent has positive item values and distinct values for distinct bundles. Start at the extremal bound with an ordered StageStar configuration in which the third bundle's one-deletion value exceeds the first bundle's full value for the third bundle's supporter. Keeping the first two bundles, one can choose the last two bundles and their supporters to preserve these conditions. Both supporters then prefer the two-deletion value of the fourth bundle to those of the first two full bundles, and weakly prefer it to the two-deletion value of the third bundle.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds.high_support_oriented`
- Dependency: [D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Reductions](Reductions.md)
