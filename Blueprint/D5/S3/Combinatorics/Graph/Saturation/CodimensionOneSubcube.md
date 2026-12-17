# Ordinary saturation by cube facets

## Abstract

For dimensions at least three, the minimum edge count of a subcube-facet-saturated graph is the cube edge count minus one more than the dimension.

**Theorem 1.1 (The minimum number of retained edges).**

$$\forall d:\mathbb{N}, 3 \leq d \Rightarrow d \times 2^{d - 1} - (d+1) = \operatorname{Least}\left(\{\operatorname{EdgeCount}\left(G\right) \mid \operatorname{Saturated}\left(G, d, d - 1\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Saturation/CodimensionOneSubcube.codimension_one_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q denote the Boolean cube graph, with edges joining vertices that differ in one coordinate. For the displayed minimum, a graph G spans Q of dimension d. It avoids ordinary copies of the cube of dimension d minus one, and adding any missing host edge creates a copy. The minimum is attained and bounds the cardinality of the edge set of every such G. The dimension-two boundary can be checked by hand. The forbidden one-dimensional cube is a single edge. The edgeless spanning graph is then the unique saturated graph, with zero edges. The displayed expression gives one in that dimension.

Each forbidden copy in the host is a coordinate facet. The deleted edges meet every facet, and each deleted edge lies alone in some facet. Choose one such facet for each deleted edge. If both facets at one coordinate are chosen, every deleted edge besides their two witnesses varies in that coordinate. With at least five deletions, two different coordinates therefore cannot both have two chosen facets. At most four deletions already satisfy the bound for d at least three. There are at most d plus one deletions.

To attain the bound, delete a direction-zero edge at each unit word in the remaining coordinates, and one direction-one edge at the zero word of each zero-coordinate layer. Each direction-zero edge is alone in the high facet corresponding to its unit word. The direction-one edges are alone in their respective layers. Each other low facet contains a direction-zero edge.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/CodimensionOneSubcube.codimension_one_saturation`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube](../Hypercube.md)
- Dependency: [D5/S3/Combinatorics/Hamming/InducedSubcubes](../../Hamming/InducedSubcubes.md)
