# Sliding Minima for Fixed-Probe Fill Costs

## Abstract

Two block scans along each capacity residue compute the exact fixed-probe cost table.

**Theorem 1.1 (Exact table values and position visits).**

$$\begin{aligned}(\forall t \le T, \operatorname{Lookup}\left(t\right) = \operatorname{Some}\left(\operatorname{MinCost}\left(t\right)\right)) \land\\\operatorname{Visits}\left(n, T\right) \le (9n+1)(T+1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/RemainderFillCost.fastCosts_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix n gap classes and a natural maximum demand T. Each class has natural weight g, size m and low count l at most m, with nonnegative lower coordinate a. For every demand from zero to T the resulting optional integer equals the original remaining-capacity recurrence. Each demand in range has a slot. An empty option in that slot denotes an unreachable demand. An admissible multi-gap profile supplies these hypotheses.

The class cost is affine on counts from zero through l and from l plus one through m. On a range with lower and upper counts L and U, write the cost as s times p plus b. With positive weight g and demand g times k plus residue d, set q to k minus p for the counts at most k. The resulting score is s times k plus b plus the tail value at g times q plus d, minus s times q. This is a clipped trailing window with q bounded above by k minus L and below by the nonnegative part of k minus U.

Once a count covers the whole demand, the tail value is the value at zero. The least legal saturating count suffices because both slopes are nonnegative. If there is no such count or the zero tail is unreachable, that term is absent. A zero weight leaves the demand unchanged and has its minimum at count zero.

Partition each residue row into blocks of the relevant window length. A forward scan accumulates block-prefix minima and a backward scan accumulates suffix minima. Each clipped window combines at most one saved prefix and one saved suffix. The rows partition all T plus one demands. Per row position each affine interval uses at most four visits, including the two scans, window combination and tail-zero comparison. One further pass combines the interval values. Initialization of the empty-tail table adds T plus one visits.

The visit count is an evaluation model for these passes. Each visit uses a bounded number of scalar comparisons, integer operations and array accesses. The count excludes residue directory entries. Maximization over probes, bit complexity, and actual wall-clock performance are outside the bound. Lemire, arXiv cs/0610046, Section 2 describes the related ordinary-window scans of van Herk and Gil–Werman. The class recurrence also needs residue indexing, clipping, partial rows and saturation.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/RemainderFillCost.fastCosts_spec`
- Dependency: [D5/S3/Combinatorics/Polycubes/MultiGapFill](MultiGapFill.md)
