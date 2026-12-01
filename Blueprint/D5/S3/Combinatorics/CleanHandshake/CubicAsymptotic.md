# The cubic extremal glove maximum

## Abstract

The normalized cubic glove maximum converges to one half given approximate internal bisections.

**Theorem 1.1 (Existence of a finite clean cost).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.exists_clean_cost_le_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.exists_clean_cost_le_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For every finite edge set a fresh glove per edge gives an attained clean cost at most the number of edges.

**Theorem 1.2 (Attainment of the minimum).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_isLeast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_isLeast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The glove number is the least member of the set of actual clean schedule costs.

**Theorem 1.3 (Side-count lower bound).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.twice_gloveNumber_ge_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.twice_gloveNumber_ge_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For a finite graph without isolated vertices, its order is at most twice the glove number. Persistence of direct-touch labels gives a unique player per touched side.

**Definition 1.4 (Admissible cubic orders).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleOrders`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The admissible orders are the even natural numbers at least four.

**Theorem 1.5 (Orders of cubic graphs).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissible_iff_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissible_iff_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For every positive n, n is admissible exactly when a simple cubic graph exists on Fin n. K4 and the product of a cycle of length at least three with K2 realize all admissible orders. Degree sum and simplicity give the converse.

**Definition 1.6 (Attained cubic values).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveValues`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The glove numbers of all simple three-regular graphs on Fin n, including disconnected graphs.

**Definition 1.7 (Extremal glove number).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The supremum of the attained cubic value set.

**Theorem 1.8 (Attained maximum).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_isGreatest`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

At each admissible order the cubic glove maximum is the greatest member of the attained value set.

**Theorem 1.9 (Order four).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The cubic maximum at order four is three, since every cubic graph of that order is complete.

**Definition 1.10 (Normalized maximum).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The real-valued cubic maximum divided by n.

**Theorem 1.11 (Normalized lower bound).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.half_le_normalizedCubicGloveMax`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.half_le_normalizedCubicGloveMax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

At every admissible order the normalized maximum is at least one half.

**Definition 1.12 (Crossing neighbors).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingNeighbors`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingNeighbors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The neighbors of a vertex with a different Boolean color.

**Definition 1.13 (Exceptional vertices).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.badVertices`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.badVertices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The vertices having strictly more than one crossing neighbor.

**Definition 1.14 (Crossing edges).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingEdges`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingEdges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The graph edges whose endpoints have distinct colors.

**Definition 1.15 (Omitted crossing edges).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.omittedCrossingEdges`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.omittedCrossingEdges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The crossing edge set minus the selected edge set.

**Definition 1.16 (Matching predicate).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsMatching`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsMatching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

Two selected edges with a shared vertex are equal.

**Definition 1.17 (Bisection predicate).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsBisection`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsBisection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The two Boolean color classes have equal size.

**Theorem 1.18 (Internal cubic vertex).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.internal_iff_crossing_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.internal_iff_crossing_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

In a cubic graph, for any Boolean coloring and any vertex, having at least half of its neighbors on the same side is equivalent to having at most one crossing neighbor.

**Theorem 1.19 (Exceptional-edge repair count).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossing_matching_repair_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossing_matching_repair_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For every finite cubic graph and Boolean coloring, a matching contained in the crossing edges omits at most three times the number of exceptional vertices. Remove every crossing edge incident to an exceptional vertex, each of which has exactly three incident edges.

**Theorem 1.20 (Boolean bisection bound).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_le_crossing_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_le_crossing_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For a finite graph with an equal Boolean bisection and a matching of crossing edges, the glove number is at most half the order plus the number of omitted crossing edges.

**Definition 1.21 (Approximate internal bisections).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.ApproximateInternalBisection`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.ApproximateInternalBisection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

For every real delta strictly between zero and one, a threshold N works for every admissible n at least N and every cubic graph on Fin n. There is an equal Boolean bisection with at most delta times n exceptional vertices. This specializes the internal part of Anastos, Cooley, Kang and Kwan, Theorem 1.4.

**Theorem 1.22 (Uniform error bound).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_epsilon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_epsilon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

Assume ApproximateInternalBisection. For every positive real epsilon, a threshold N works at every admissible order n at least N. Every cubic graph on Fin n has normalized glove number strictly below one half plus epsilon, and the attained normalized maximum lies between one half inclusive and one half plus epsilon exclusive. Use delta equal to the minimum of epsilon divided by four and one half, then apply the matching repair count.

**Definition 1.23 (Admissible-order filter).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The intersection of the atTop filter and the principal filter of admissible cubic orders.

**Theorem 1.24 (Unbounded admissible orders).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop_neBot`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop_neBot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

The admissible-order filter is nontrivial because each natural threshold N has an admissible order 2(N+2) beyond it.

**Theorem 1.25 (Convergence to one half).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

Assuming ApproximateInternalBisection, the normalized cubic glove maximum tends to one half along the admissible-order filter by the uniform upper estimates and the lower bound.

**Theorem 1.26 (Cubic Problem 2).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_limsup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_limsup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Acknowledgement.* Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan (2025). *Partitioning problems via random processes*. DOI: [10.1112/jlms.70010](https://doi.org/10.1112/jlms.70010). URL: <https://arxiv.org/abs/2307.06453v2>.

*Commentary.*

Assuming ApproximateInternalBisection, the limsup of the normalized cubic glove maximum along the admissible-order filter is one half. The paper proof supplies this explicit premise from the published Theorem 1.4.

## References

- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.ApproximateInternalBisection`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsBisection`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.IsMatching`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleAtTop_neBot`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissibleOrders`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.admissible_iff_cubic`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.badVertices`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingEdges`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossingNeighbors`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.crossing_matching_repair_count`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_epsilon`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_four`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveMax_isGreatest`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.cubicGloveValues`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.exists_clean_cost_le_edges`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_isLeast`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.gloveNumber_le_crossing_matching`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.half_le_normalizedCubicGloveMax`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.internal_iff_crossing_le_one`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_limsup`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_tendsto`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.omittedCrossingEdges`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.twice_gloveNumber_ge_card`
- Dependency: [D5/S3/Combinatorics/CleanHandshake/Complete](Complete.md)
- Dependency: [D5/S3/Combinatorics/CleanHandshake/CubicRepair](CubicRepair.md)
