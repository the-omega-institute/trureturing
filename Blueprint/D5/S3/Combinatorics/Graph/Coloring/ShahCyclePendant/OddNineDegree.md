# An octagon with an odd number of pendant leaves

## Abstract

The ordinary Ramsey number of an octagon with an odd number of pendant leaves.

**Theorem 1.1 (Forcing above degree k + 6).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.copy_of_high_degree_odd_octagon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.copy_of_high_degree_odd_octagon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be odd and at least nine. In a red-blue coloring on 2k + 7 vertices, a vertex with at least k + 7 red neighbors forces an ordinary octagon with k leaves in one color. Avoidance excludes both a red seven-vertex path within that neighborhood and an alternating red path with four vertices in it. The resulting degree-sum bound yields a vertex with enough blue neighbors inside the neighborhood for a blue octagon, and enough blue neighbors in the entire host for the leaves.

At k = 9 and red degree 16, the internal red degree sum is at most 76 and the crossing count at most 50. Including the 16 edges to the original vertex gives a sum of at most 142, so the selected vertex has red degree at most eight.

**Theorem 1.2 (Forcing at order 2k + 7).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ordinaryForces_octagonPendant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ordinaryForces_octagonPendant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Choose a vertex of maximum degree over both colors and call its maximizing color red. Write d for its red degree and a for its blue degree. When d is below k + 7, the opposite neighborhood has at least k vertices. Its red five-vertex paths are excluded by the attachment argument. Distinct attachments close an octagon at the maximum-degree vertex. A single common attachment either exceeds the degree maximum or leaves a complete blue crossing large enough to give the target.

If a = d, apply the attachment argument in both colors and sum the crossing counts. If d is between k + 4 and k + 6, the red degree lower bound on the opposite neighborhood contradicts the combined internal and crossing edge bounds. The high-degree argument covers d at least k + 7.

**Theorem 1.3 (Exact ordinary Ramsey number).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ramsey_octagonPendant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ramsey_octagonPendant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Acknowledgement.* Richard M. Low and Ardak Kapbasov (2026). *Diagonal graph Ramsey numbers of even cycles with pendant edges*. URL: <https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8>.

*Commentary.*

For every odd k at least nine, the least positive forcing order of the octagon with k leaves at one vertex is 2k + 7. At order 2k + 6, color two cliques of size k + 3 red and their crossing edges blue. A connected red copy would need k + 8 vertices on one side. In a blue copy, four cycle vertices and all k leaves must lie on the side opposite the root. Both requirements exceed the side size, and restrictions of the coloring give avoidance at all smaller orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.copy_of_high_degree_odd_octagon`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ordinaryForces_octagonPendant`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.ramsey_octagonPendant`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant](OctagonPendant.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum](PathDegreeSum.md)
