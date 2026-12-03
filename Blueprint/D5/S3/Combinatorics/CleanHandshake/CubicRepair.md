# Finite glove repair

## Abstract

A clean schedule using at most half the order plus the repair count.

**Definition 1.1 (Attainable glove costs).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveCosts`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveCosts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

A cost is attained when some schedule of the given finite simple graph has a clean trace and uses exactly that many physical gloves.

**Definition 1.2 (Least glove cost).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

The glove number is the infimum of all attainable clean schedule costs.

**Definition 1.3 (Crossing edge).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.Crosses`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicRepair.Crosses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

An unordered pair crosses a set if exactly one endpoint belongs to it.

**Definition 1.4 (Repair edges).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.repairEdges`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicRepair.repairEdges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

The repair edges are the original graph edges that cross the cut and lie outside the selected subgraph.

**Theorem 1.5 (Clean schedule with a repair phase).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.exists_clean_schedule_bisection_repair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicRepair.exists_clean_schedule_bisection_repair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

For finite equal halves X and its complement, let M be a subgraph that is a matching of crossing edges. There is a schedule on the original graph with a clean trace and cost at most the cardinality of X plus the number of repair edges. Every retained edge precedes every repair edge. Extend M to a pairing of the halves, allocate a glove per pair, perform within-X moves, matched crossings, and within-complement moves in order, then use one distinct fresh glove for each repair edge.

**Theorem 1.6 (Finite repair inequality).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber_le_bisection_repair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber_le_bisection_repair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

For a finite simple graph with an equal bisection and a crossing matching, the glove number is at most half the order plus the number of crossing graph edges outside the matching. The constructed clean schedule covers each original edge exactly once.

## References

- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.Crosses`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.exists_clean_schedule_bisection_repair`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveCosts`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber_le_bisection_repair`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicRepair.repairEdges`
- Dependency: [D5/S3/Combinatorics/CleanHandshake/Model](Model.md)
