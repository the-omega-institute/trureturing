# Envy-free allocation up to any two goods

## Abstract

Every instance of up to four agents with nonnegative additive valuations has a complete EF2X allocation.

**Theorem 1.1 (Existence for one through four agents).**

Lean statement: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo.exists_ef2x`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo.exists_ef2x` (`✓ std3`). ∎

*Citation.* Arash Ashuri, Vasilis Gkatzelis, and Alkmini Sgouritsa (2025). *EF2X Exists for Four Agents*. URL: <https://arxiv.org/abs/2412.00254v2>.

*Commentary.*

For one to four agents and any finite set of goods, each good is assigned to exactly one agent. Valuations are nonnegative and additive, including zero values.

For each ordered pair of agents, remove any set of two goods from the second agent's assigned bundle, or the entire bundle if it contains fewer than two. The first agent values her full bundle at least as much as the remaining goods in the second bundle, using her own additive valuation on both.

The additive proof maximizes the designated evaluator's minimum over unassigned bundles. Exchanges between the last two bundles preserve their cardinalities and the holders' support. Threshold bisection handles some exchange cases. In the last case a second extremum on the cardinality of the third bundle forces a transfer. The resulting strict comparisons either improve the first extremum or give a Hall matching.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo.exists_ef2x`
- Dependency: [D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize](EnvyFreeUpToTwo/MaximumSize.md)
