# Shelling the four-cut complexes of circular and Möbius ladders

## Abstract

Four-cut shellability of circular and Möbius ladders at every size at least five.

**Theorem 1.1 (Question 9.3 at k = 4 for both seams and every n ≥ 5).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.rowGraph_hasCutShelling_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.rowGraph_hasCutShelling_four` (`✓ std3`). ∎

*Resolves.* `Problems/agarwal-basak-dubey-ghosh-ladder-cut4-shellability` (proved) by `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.rowGraph_hasCutShelling_four`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agarwal-basak-dubey-ghosh-ladder-cut4-shellability","declaration_gid":"D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.rowGraph_hasCutShelling_four","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

For every natural number n ≥ 5, the four-cut complex of the physical row graph is shellable for both Boolean seams. The false seam closes the two rows separately to form the circular ladder, and the true seam crosses the two rows to form the Möbius ladder. Facets are the complements of disconnected induced four-sets.

In `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order.fourCutOrder`, an earlier set S and later set T admit an earlier U with U ∖ T = {w} for a vertex w in S ∖ T. If the minima differ, inserting the earlier minimum works away from the two blocked targets. Those targets admit exchanges with another vertex. Within a minimum block, the proof uses the neighbor and tail comparisons and the local bounds on common neighbors. The seam target comes last in that block and has its own repair.

Taking complements, the singleton difference becomes a ridge of the facet indexed by T that contains its intersection with the facet indexed by S. Apply `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order.fourCutOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.rowGraph_hasCutShelling_four`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order](LadderCut4Order.md)
