# Locating colorings of finite projective planes

## Abstract

A single proper coloring improves the two upper bounds from order 33 onwards.

**Definition 1.1 (The incidence graph).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.incidenceGraph`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.incidenceGraph` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

For point and line types with a membership relation, take their disjoint sum as vertices. A point and a line are adjacent exactly when incident. Each side is independent.

**Definition 1.2 (Neighbor colors).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.neighborColors`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.neighborColors` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

Given a proper coloring C and a vertex v, collect exactly the labels of vertices adjacent to v.

**Definition 1.3 (Neighbor-locating predicate).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.NeighborLocating`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.NeighborLocating` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

Every pair of distinct vertices in the same class of a proper coloring has distinct neighbor-color sets.

**Definition 1.4 (Distance to an occupied class).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.colorDistance`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.colorDistance` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

For a finite vertex type and an occupied color, take the minimum of the graph distances from the vertex to members of the color fiber.

**Definition 1.5 (Locating predicate).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.Locating`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.Locating` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

In a finite graph, every pair of distinct vertices of the same color has unequal distances to at least one occupied color class.

**Theorem 1.6 (Neighbor colors distinguish distances).**

$$\forall (V A : Type) [\operatorname{Fintype}\left(V\right)] (G : \operatorname{SimpleGraph}\left(V\right)) (C : \operatorname{Coloring}\left(G, A\right)), \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{NeighborLocating}\left(C\right) \Rightarrow \operatorname{Locating}\left(C\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.locating_of_neighborLocating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Acknowledgement.* Zoltán Blázsik, Zoltán Lóránt Nagy (2016). *Partition dimension of projective planes*. DOI: [10.48550/arXiv.1611.09637](https://doi.org/10.48550/arXiv.1611.09637). URL: <https://arxiv.org/abs/1611.09637v1>.

*Commentary.*

In a finite connected graph a color present in just one neighbor profile is occupied. Properness excludes the common vertex color. The minimum distance is one on the side that sees the color and greater than one on the other.

**Theorem 1.7 (Connectivity of the incidence graph).**

$$\forall (P L : Type) [\operatorname{Membership}\left(P, L\right)] [\operatorname{ProjectivePlane}\left(P, L\right)] , \operatorname{Connected}\left(\operatorname{incidenceGraph}\left(P, L\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.incidence_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Acknowledgement.* Zoltán Blázsik, Zoltán Lóránt Nagy (2016). *Partition dimension of projective planes*. DOI: [10.48550/arXiv.1611.09637](https://doi.org/10.48550/arXiv.1611.09637). URL: <https://arxiv.org/abs/1611.09637v1>.

*Commentary.*

Joining lines connect pairs of points and intersection points connect pairs of lines. One incidence edge joins the two sides.

**Theorem 1.8 (The two bounds at an explicit order).**

$$\begin{aligned}&\forall (P L : Type) [\operatorname{Membership}\left(P, L\right)] [\operatorname{ProjectivePlane}\left(P, L\right)] [\operatorname{Fintype}\left(P\right)] [\operatorname{Fintype}\left(L\right)] ,\\&\operatorname{let}\left(q, \operatorname{order}\left(P, L\right)\right), \operatorname{let}\left(h, \operatorname{clog}\left(2, q + 1\right)\right), \operatorname{let}\left(A, \operatorname{Option}\left(\operatorname{Sum}\left(\operatorname{Fin}\left(4 \cdot h + 1\right), \operatorname{Fin}\left(h\right)\right)\right)\right),\\&33 \le q \Rightarrow \exists (C : \operatorname{Coloring}\left(\operatorname{incidenceGraph}\left(P, L\right), \operatorname{Sum}\left(A, A\right)\right)), \operatorname{Locating}\left(C\right) \land \operatorname{NeighborLocating}\left(C\right) \land\\&\operatorname{card}\left(\operatorname{colorClasses}\left(C\right)\right) \le 2 \cdot (5 \cdot h + 2) \land 2 \cdot (5 \cdot h + 2) < 2 \cdot q \land\\&(256 \le q \Rightarrow \operatorname{card}\left(\operatorname{colorClasses}\left(C\right)\right) \le 2 \cdot (2 + 16 \cdot h) \land 2 \cdot (2 + 16 \cdot h) < 2 \cdot q)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.exists_locating_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Acknowledgement.* Zoltán Blázsik, Zoltán Lóránt Nagy (2016). *Partition dimension of projective planes*. DOI: [10.48550/arXiv.1611.09637](https://doi.org/10.48550/arXiv.1611.09637). URL: <https://arxiv.org/abs/1611.09637v1>.

*Commentary.*

Use the one-sided colorings on the plane and its dual. The two disjoint palettes give a proper coloring, and the incident color profiles distinguish pairs on each side. The distance test follows by connectivity. The count uses the nonempty color classes. At order 256 and above the final two inequalities give the registered bound and its strict improvement on 2q.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.Locating`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.NeighborLocating`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.colorDistance`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.exists_locating_coloring`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.incidenceGraph`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.incidence_connected`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.locating_of_neighborLocating`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence.neighborColors`
- Dependency: [D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils](Pencils.md)
