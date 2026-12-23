# One and two leaves at each center

## Abstract

Spanning color-omitting balanced double stars on four and six vertices.

**Theorem 1.1 (The four-vertex path).**

$$\forall chi \in \operatorname{Coloring}\left(1\right),\; \operatorname{HasSpanningCopy}\left(chi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases.has_spanning_copy_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

In an avoiding coloring every color has positive degree at every vertex. On four vertices the three degrees sum to three, so each color is a perfect matching. Two vertices from different edges of a matching satisfy the criterion for omitting it.

**Theorem 1.2 (Two leaves at each center).**

$$\forall chi \in \operatorname{Coloring}\left(2\right),\; \operatorname{HasSpanningCopy}\left(chi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases.has_spanning_copy_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

A color of degree one at a vertex forces all vertices of degree at most two in that color into the closed neighborhood of its sole neighbor. At most three vertices can have degree at most two there. A vertex of degree at least three in this color has degree one in both other colors. The resulting three disjoint sets of vertices with degree at least three would require at least nine vertices in the six-vertex host.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases.has_spanning_copy_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases.has_spanning_copy_two`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness](SixLeafWitness.md)
