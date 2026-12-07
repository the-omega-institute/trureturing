# Petersen expansion and its edge gadgets

## Abstract

The expanded Petersen graph supplies a cubic coloring obstruction and an explicit five-color decomposition certificate.

Replace one Petersen vertex by a triangle and attach each of its three former neighbors to a different triangle vertex. This gives a cubic graph with 12 vertices and 18 edges. Retain each base edge and add a separate copy of the complete graph on seven vertices with one edge deleted. Attach the terminals of the deleted edge to the two base endpoints.

**Theorem 1.1 (The two attachments).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.crossing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.crossing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The cut of a gadget's seven vertices in the actual witness graph contains precisely its two attachments.

**Theorem 1.2 (Twenty edges in each gadget).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.inside_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.inside_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Each gadget has 20 internal graph edges. Its two attachments are outside this count.

**Theorem 1.3 (Edges in the enlarged gadget).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.closure_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.closure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The induced subgraph on a gadget and its two base endpoints contains the internal edges, the two attachments and the retained base edge.

**Theorem 1.4 (The base has no proper three-edge coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.no_proper_coloring`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.no_proper_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Every color in a proper three-edge coloring of the cubic base would cover each vertex once. At each uncovered vertex, the complete matching search can choose that color's incident edge. The eight enumerated perfect matchings intersect pairwise, so two disjoint color classes cannot occur.

**Definition 1.5 (The sixty colored cyclic words).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCycles`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCycles` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Six lifted base cycles and three local six-cycles in each of the 18 gadgets give the ordered certificate. Each row records one color and a cyclic list of vertex labels.

**Definition 1.6 (Normalized edge lists).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeListOK`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeListOK` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

For a list of pairs on any finite vertex interval, the test requires increasing endpoints in each pair and strictly increasing keys for successive pairs.

**Theorem 1.7 (Exact multiplicities from the band checks).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeCoverageOK_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeCoverageOK_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Partition normalized edge pairs by the quotient of the first endpoint by twelve. The bands cover all 138 possible first endpoints. Checking list permutation separately in every band is equivalent to checking that the concatenated cycle-edge list is a permutation of the graph edge list.

**Theorem 1.8 (The five-color certificate passes).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCertificateOK_checked`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCertificateOK_checked` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The displayed lists pass the checks for 414 edges, normalized order, degree six, cycle length and distinct vertices, and exact edge multiplicities. Each of the five colors occurs, and distinct cycles within each color are vertex-disjoint. The word and edge-set interpretation of these checks gives the colored decomposition of the witness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.closure_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.crossing_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeCoverageOK_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.edgeListOK`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.inside_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.no_proper_coloring`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCertificateOK_checked`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCycles`
