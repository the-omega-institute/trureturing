# The coordinate graph of Araujo-Pardo et al.

## Abstract

Both improved upper bounds for the graph on the paper's point and line labels.

**Definition 1.1 (Point and line labels).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.CoordinateLabel`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.CoordinateLabel` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

Over a field K the affine labels are pairs of elements of K. The other labels are an indexed family with one index per element of K, and one infinity symbol. Points and lines use separate copies of this label type.

**Definition 1.2 (Coordinate incidence).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateIncidence`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateIncidence` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

The affine point (x,y) lies on [m,b] exactly when y=mx+b, and on the vertical line L_i exactly when x=i. P_i lies on the lines of slope i and on the line at infinity. P_∞ lies on every vertical line and on the line at infinity. The line at infinity contains no affine points.

**Definition 1.3 (The graph on the source labels).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateGraph`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateGraph` (`✓ std3`).

*Citation.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

The point and line label types form the disjoint sides of a simple graph. Its cross-side adjacency is precisely coordinate incidence.

**Definition 1.4 (The homogeneous coordinate isomorphism).**

$$\forall (K : Type) [\operatorname{Field}\left(K\right)] [\operatorname{Fintype}\left(K\right)] , \operatorname{let}\left(R, \operatorname{Projectivization}\left(K, \operatorname{Fin}\left(3\right) \to K\right)\right), \operatorname{GraphIso}\left(\operatorname{coordinateGraph}\left(K\right), \operatorname{incidenceGraph}\left(R, R\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateGraphIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Commentary.*

Write R for the projectivization of triples over K. The point representatives are [x:y:1], [1:i:0], and [0:1:0]. The line representatives are [−m:1:−b], [1:0:−i], and [0:0:1].

The representatives are pairwise distinct up to scaling on each side and the two finite counts agree. All cross-side incidences agree with orthogonality in Mathlib's Configuration.ofField.

**Theorem 1.5 (Both locating bounds for the source graph).**

$$\begin{aligned}&\forall (K : Type) [\operatorname{Field}\left(K\right)] [\operatorname{Fintype}\left(K\right)] , \operatorname{let}\left(q, \operatorname{card}\left(K\right)\right), \operatorname{let}\left(h, \operatorname{clog}\left(2, q + 1\right)\right), \operatorname{let}\left(A, \operatorname{Option}\left(\operatorname{Sum}\left(\operatorname{Fin}\left(4 \cdot h + 1\right), \operatorname{Fin}\left(h\right)\right)\right)\right),\\&33 \le q \Rightarrow \exists (C : \operatorname{Coloring}\left(\operatorname{coordinateGraph}\left(K\right), \operatorname{Sum}\left(A, A\right)\right)),\\&\operatorname{Locating}\left(C\right) \land \operatorname{NeighborLocating}\left(C\right) \land \operatorname{card}\left(\operatorname{colorClasses}\left(C\right)\right) \le 2 \cdot (5 \cdot h + 2) \land 2 \cdot (5 \cdot h + 2) < 2 \cdot q \land\\&(256 \le q \Rightarrow \operatorname{card}\left(\operatorname{colorClasses}\left(C\right)\right) \le 2 \cdot (2 + 16 \cdot h) \land 2 \cdot (2 + 16 \cdot h) < 2 \cdot q)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.exists_coordinate_locating_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno, C. Hernando (2026). *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*. DOI: [10.48550/arXiv.2612.25442](https://doi.org/10.48550/arXiv.2612.25442). URL: <https://arxiv.org/abs/2612.25442v1>.

*Acknowledgement.* Zoltán Blázsik, Zoltán Lóránt Nagy (2016). *Partition dimension of projective planes*. DOI: [10.48550/arXiv.1611.09637](https://doi.org/10.48550/arXiv.1611.09637). URL: <https://arxiv.org/abs/1611.09637v1>.

*Commentary.*

For every finite field of order q at least 33, the same proper coloring witnesses the locating and neighbor-locating bounds. The occupied color classes are counted. The graphs are connected, so the minimum uses ordinary shortest-path distance.

Pull the coloring back through the coordinate isomorphism. The field size is the projective-plane order. The final two inequalities give the registered bound for q at least 256. Question 2 in §5 also asks about the prime powers from 6 through 32.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.CoordinateLabel`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateGraph`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateGraphIso`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.coordinateIncidence`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.exists_coordinate_locating_coloring`
- Dependency: [D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence](Incidence.md)
