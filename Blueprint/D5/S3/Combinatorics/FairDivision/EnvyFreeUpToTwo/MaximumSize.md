# Largest supported bundle

## Abstract

Largest supported bundle.

**Theorem 1.1 (Largest supported bundle).**

Lean statement: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize.low_support_common`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize.low_support_common` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arash Ashuri, Vasilis Gkatzelis, and Alkmini Sgouritsa (2025). *EF2X Exists for Four Agents*. URL: <https://arxiv.org/abs/2412.00254v2>.

*Commentary.*

Assume no complete EF2X allocation exists and that each agent has positive item values and distinct values for distinct bundles. Start at the extremal bound with an ordered StageStar configuration. The third bundle has maximum cardinality among LargeLast configurations and its one-deletion value is at most the first bundle's full value for the third bundle's supporter. Both supporters weakly prefer the fourth bundle to the third after two deletions and strictly prefer it to either of the first two full bundles. For the fourth bundle's supporter, inserting one of its cheapest goods into the third bundle makes that enlarged bundle's one-deletion value strictly greater than the fourth bundle's original one-deletion value.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize.low_support_common`
- Dependency: [D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds](ExchangeBounds.md)
