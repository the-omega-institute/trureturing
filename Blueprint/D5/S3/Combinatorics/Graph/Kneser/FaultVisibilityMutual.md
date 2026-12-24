# The high-fault mutual visibility maximum

## Abstract

The exact high-fault mutual visibility maximum follows from the threshold-two count of selected pairs.

**Theorem 1.1 (Exact mutual maximum on the original Kneser graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-high-fault-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-high-fault-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For natural numbers n and r with 7≤n and 2r+3≤n, take k=(n−3 choose 2)−1−r. A selected set is admissible if every distinct nonadjacent pair of selected vertices has k+1 internally disjoint shortest paths in the original Kneser graph, with all internal vertices outside the set.

The greatest admissible cardinality is n−1+r for n≥2r+5 and n+r for n=2r+3 or 2r+4, subject to four groups of exceptions. It is 10 for r=1 and n in {7,8,9}, 11 for r=2 and n in {7,8,9}, 15 for r=3 and n in {9,10,11,12}, and 16 at (n,r)=(11,4).

The mutual shortest-path bridge identifies the feasible cardinalities with those of the threshold-two counting theorem. At high maximum degree every active triple contains a fixed center and the remaining edges form a matching. At low maximum degree an incidence count over neighbor pairs gives the bound, with a finite arithmetic reduction and a saturated-neighborhood contradiction at the small orders. Stars with leaf matchings and cliques with an optional disjoint edge attain the bounds.

Cicerone gives the mutual value n−1 at r=0 in equation (23), and Table 3 and its caption give the overlapping finite values 11 and 10 at n=7 and r=2 and 1, respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting](CiceroneHighFaultMutualCounting.md)
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibility](FaultVisibility.md)
