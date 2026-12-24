# The path minimizes the four-vertex path homomorphism count

## Abstract

Among trees of each finite order, the path uniquely minimizes the number of homomorphisms to the four-vertex path.

**Theorem 1.1 (Strict comparison with the path).**

$$\forall V \in Type*,\; [\operatorname{Finite}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{IsTree}\left(G\right) \Rightarrow \left(\left(\neg \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, \operatorname{pathGraph}\left(\operatorname{card}\left(V\right)\right)\right)\right)\right) \Rightarrow \operatorname{homCount}\left(\operatorname{pathGraph}\left(\operatorname{card}\left(V\right)\right), \operatorname{pathGraph}\left(4\right)\right) < \operatorname{homCount}\left(G, \operatorname{pathGraph}\left(4\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal.homCount_pathFour_lt_of_not_iso_pathGraph` (`✓ std3`). ∎

*Citation.* David Galvin, Phillip Marmorino, Emily McMillon, JD Nir, and Amanda Redlich (2025). *Hoffman-London graphs: When paths minimize H-colorings among trees*. DOI: [10.48550/arXiv.2512.23828](https://doi.org/10.48550/arXiv.2512.23828). URL: <https://arxiv.org/abs/2512.23828v1>.

*Commentary.*

Here card is Nat.card, and GraphIso is the type of simple-graph isomorphisms between the two graphs.

This is an independent formal derivation of the four-vertex special case of [Galvin et al., Theorem 4.6, PDF p. 16](https://arxiv.org/pdf/2512.23828v1#page=16).

Split independent sets according to whether they contain a leaf. The two counts come from deleting just the leaf or deleting both the leaf and its unique neighbor. On a path this yields the Fibonacci recurrence.

The same recurrence gives a lower bound for every forest. An isolated vertex gives a strict bound once the forest has at least two vertices. In the leaf case, equality forces equality in both smaller forests. Their preconnectedness and the absence of cycles imply that the leaf's neighbor has at most one other neighbor. All other vertices inherit the bound of two neighbors from the smaller forest.

In a tree with this neighbor bound, a longest path spans every vertex. An edge to a vertex outside the path would extend it at an endpoint or give an interior vertex a third neighbor. Acyclicity rules out additional edges. The orientation factor of two converts the independent-set comparison into the homomorphism comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal.homCount_pathFour_lt_of_not_iso_pathGraph`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour](PathFour.md)
