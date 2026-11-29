# A subdivided Cayley digraph

## Abstract

A loopless strongly connected finite digraph whose automorphisms are precisely left translations.

Frucht's graph realization theorem gives classical existence for finite groups. This construction keeps each path and position explicit so later weighted constructions for Question 43 can assign weights to individual arrows. See R. Frucht, Herstellung von Graphen mit vorgegebener abstrakter Gruppe, Compositio Mathematica 6 (1939), 239–250. https://www.numdam.org/item/CM_1939__6__239_0/

**Definition 1.1 (Distinct path lengths).**

Lean statement: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.labelCode`

*Formalization.* `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.labelCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite H, an enumeration of Option H gives an injective natural-number code c. All the graph definitions and proofs work with any such injection. The extra label none has value 1 and some h has value h. Thus none and some 1 remain distinct labels even for the trivial group.

**Definition 1.2 (Arrows on the subdivided paths).**

Lean statement: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj`

*Formalization.* `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertex type has one core vertex for each g in H. For every g and label l, the path to the core at g times the value of l has c(l) + 1 internal vertices. An arrow from the core at g enters at position c(l). At each positive position the only arrow decreases the position by one. At position zero the only arrow goes to the target core. The vertex type is finite when H is finite.

**Theorem 1.3 (Looplessness).**

Lean statement: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj_irrefl`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj_irrefl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arrows between the core and the internal vertices change vertex kind. An arrow between internal vertices strictly decreases the position.

**Theorem 1.4 (Strong connectivity).**

Lean statement: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.stronglyConnected`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.stronglyConnected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting at an internal vertex, follow the remaining arrows to its target core. To travel from the core at g to the core at h, take the path labeled some (g⁻¹h). To reach an internal target, enter its path from its starting core and stop at its position. These paths give reflexive-transitive reachability for every ordered pair of vertices.

**Definition 1.5 (All automorphisms).**

Lean statement: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.autEquiv`

*Formalization.* `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.autEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every core has at least two distinct successors and every internal vertex has one. An automorphism preserves the first time a path from an internal vertex hits a vertex with two distinct successors. At the first internal vertex this time is c(l) + 1, which identifies the label. The unique successors then determine every subsequent image. If f is the resulting permutation of the cores, the target of the path labeled some h gives f(gh) = f(g)h. In particular f(g) = f(1)g. Left translation changes the starting group element at every vertex and preserves the label and position. The map taking a group element to this translation is a multiplicative equivalence from H to the group of permutations preserving adjacency in both directions. Its inverse reads the image of the core at 1.

## References

- Truth anchor: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj`
- Truth anchor: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.adj_irrefl`
- Truth anchor: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.autEquiv`
- Truth anchor: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.labelCode`
- Truth anchor: `D5/S3/FiniteGroups/CayleyDigraph/Subdivision.stronglyConnected`
- Dependency: [D5/S3/FiniteGroups/SuccessorQuotient](../SuccessorQuotient.md)
