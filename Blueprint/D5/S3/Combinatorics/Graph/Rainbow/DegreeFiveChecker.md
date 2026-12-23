# Certificates for four saturated centres

## Abstract

A table checker covers the internal arcs and merge trees cover all legal exterior identifications.

**Theorem 1.1 (Table-search soundness).**

Lean statement: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTables_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTables_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a seed, certificate list, remaining cells, accumulated arcs and an arbitrary table, assume the value of each remaining cell belongs to that cell's choices. If the completed arc list is legal, passes the endpoint test and checkTables accepts, certifies accepts that arc list. Induct on the remaining cells. A nonzero entry from a legal completion cannot fail the local legality test.

**Theorem 1.2 (Every avoiding completion factors through a child).**

Lean statement: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.avoiding_completion_coarsens_child`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.avoiding_completion_coarsens_child` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A completion keeps the four core vertices separated from all other labels and sends the symbolic arcs to a legal list of realised arcs. If a locally displayed path has no rainbow image, two exterior labels on the path have the same image. Their merge preserves legality and the completion factors through it.

**Theorem 1.3 (Merge-tree soundness).**

Lean statement: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTree_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTree_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every fuel value, symbolic arc list, certificate tree, vertex type, coloured relation and completion map, acceptance of the tree and a valid completion imply a rainbow four-arc path in the completing relation. Induct on fuel and descend through the legal child forced by an avoiding completion. A leaf excludes avoidance because it has no legal child.

**Theorem 1.4 (Every seed is covered).**

Lean statement: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.all_seeds_checked`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.all_seeds_checked` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every member of the twelve-element seed list, checkTables accepts from the full twelve off-diagonal core positions and the empty arc accumulator using that seed's certificates. Each seed splits into legal three-cell prefixes. The prefix induction joins the checked continuations.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.all_seeds_checked`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.avoiding_completion_coarsens_child`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTables_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.checkTree_sound`
