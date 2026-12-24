# Homomorphisms into the four-vertex path

## Abstract

An independent set specifies exactly the vertices sent to the endpoints.

**Theorem 1.1 (Independent sets and orientations).**

$$\forall V \in Type*,\; [\operatorname{Finite}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \left(\operatorname{IsBipartite}\left(G\right) \Rightarrow \operatorname{homCount}\left(G, \operatorname{pathGraph}\left(4\right)\right) = 2 \cdot \operatorname{card}\left(\{s: \operatorname{Set}\left(V\right) \mid \operatorname{IsIndepSet}\left(G, s\right)\}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour.homCount_pathFour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a bipartition of the connected source. The image of a chosen vertex determines whether the map preserves or reverses the two classes. Within each class there is exactly one endpoint and one interior vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour.homCount_pathFour`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts](HomCounts.md)
