# Strongly connected blocks and positive Perron vectors

## Abstract

Spectral radius and positive Perron weights of strongly connected principal blocks.

**Definition 1.1 (Reachability in a positive-entry graph).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.contactReach`

*Formalization.* `D5/S3/Geometry/FrankTiles/PerronComponents.contactReach` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a finite matrix A, reachability is the reflexive transitive closure of the directed positive-entry relation.

**Definition 1.2 (The strongly connected block).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.contactComponent`

*Formalization.* `D5/S3/Geometry/FrankTiles/PerronComponents.contactComponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The component of i consists of all vertices reachable from i and able to reach i.

**Definition 1.3 (Principal matrix on a component).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.componentMatrix`

*Formalization.* `D5/S3/Geometry/FrankTiles/PerronComponents.componentMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Restrict rows and columns of A to the subtype of vertices of a finite state set.

**Theorem 1.4 (Mutual reachability criterion).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.mem_contactComponent`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PerronComponents.mem_contactComponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A vertex j belongs to the component of i exactly when each reaches the other in the positive-entry graph.

**Theorem 1.5 (No component exceeds the core radius).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.signedComponentRadius_le_contactRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PerronComponents.signedComponentRadius_le_contactRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For positive k and every signed-core vertex, the radius of its strongly connected principal block is at most the full contact radius.

**Theorem 1.6 (A component attains the full radius).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.exists_signedComponentRadius_eq_contactRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PerronComponents.exists_signedComponentRadius_eq_contactRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every positive k, some signed-core vertex has a strongly connected principal block of radius equal to the contactRadius(k). A finite nonnegative matrix has a maximal-modulus eigenvalue carried by a strongly connected block, and the signed and folded radii agree.

**Theorem 1.7 (Positive Perron vector from reachability).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.exists_positive_perron_of_reach`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PerronComponents.exists_positive_perron_of_reach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

On a nonempty finite index type, assume A has nonnegative real entries, every ordered pair of indices is connected by positive-entry reachability, and its real spectral radius is positive. Then there is a strictly positive vector v with Av = realRadius(A)·v. Normalize the matrix to radius one and use reachability to turn the spectral weight into a positive fixed vector.

**Theorem 1.8 (Reachability inside a component).**

Lean statement: `D5/S3/Geometry/FrankTiles/PerronComponents.component_reach`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PerronComponents.component_reach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Vertices of a strongly connected component reach one another using the positive-entry relation of the principal block, since the intermediate vertices belong to that same component.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.componentMatrix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.component_reach`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.contactComponent`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.contactReach`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.exists_positive_perron_of_reach`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.exists_signedComponentRadius_eq_contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.mem_contactComponent`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PerronComponents.signedComponentRadius_le_contactRadius`
- Dependency: [D5/S3/Geometry/FrankTiles/ContactRadius](ContactRadius.md)
- Dependency: [D5/S3/Geometry/FrankTiles/SignedContactMatrix](SignedContactMatrix.md)
