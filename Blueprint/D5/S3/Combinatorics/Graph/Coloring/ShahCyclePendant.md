# The octagon with five pendant edges

## Abstract

Lower and balanced forcing bounds for an octagon with five leaves at one vertex.

**Definition 1.1 (The target).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.target`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.target` (`✓ std3`).

*Citation.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

The thirteen-vertex graph is Shah's C₈⁵. Vertices 0 through 7 form the cycle in order. Vertices 8 through 12 each have an edge to vertex 0.

**Theorem 1.2 (An ordinary copy).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.copy_of_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.copy_of_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

An injective octagon and five distinct additional neighbors of its root embed the target. Additional host edges are permitted.

**Theorem 1.3 (Avoidance through order sixteen).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.not_ordinaryForces_of_le_sixteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.not_ordinaryForces_of_le_sixteen` (`✓ std3`). ∎

*Citation.* Richard M. Low and Ardak Kapbasov (2026). *Diagonal graph Ramsey numbers of even cycles with pendant edges*. URL: <https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8>.

*Commentary.*

Color the edges within two disjoint sets of eight vertices red and all cross edges blue, as in Theorem 3.6 of Low and Kapbasov. A red copy of the connected target needs thirteen vertices in one clique. A blue copy needs four cycle vertices and five distinct leaves on the side opposite the root, which has only eight vertices. Restricting this coloring gives avoidance at every smaller order.

**Theorem 1.4 (Forcing in the balanced colorings).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.balanced_forces`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.balanced_forces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Suppose every vertex has eight red neighbors in the complete host of order seventeen. Under avoidance, the red internal degree sum in a blue neighborhood and the blue internal degree sum in a red neighborhood are each at most twenty-six. A five-vertex path with distinct attachments to the other neighborhood would give the cycle and leave enough neighbors at the root. Counting the crossing in the two colors forces the internal degree sums to add to sixty-four.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.balanced_forces`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.copy_of_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.not_ordinaryForces_of_le_sixteen`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.target`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey](YoshidaTargetRamsey.md)
