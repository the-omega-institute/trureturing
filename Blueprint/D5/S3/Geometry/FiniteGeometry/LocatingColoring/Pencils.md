# Distinguishing point profiles by line colors

## Abstract

A finite count and binary labels separate all points by their incident line colors.

**Definition 1.1 (Incident line colors).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.lineColorProfile`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.lineColorProfile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For point and line types with a membership relation, the profile of a point x under a line coloring f is the set of labels f(l) for lines l incident with x.

**Theorem 1.2 (Line colors distinguish all points).**

$$\begin{aligned}&\forall (P L : Type) [\operatorname{Membership}\left(P, L\right)] [\operatorname{ProjectivePlane}\left(P, L\right)] [\operatorname{Finite}\left(P\right)] [\operatorname{Finite}\left(L\right)] (h : Nat),\\&\operatorname{let}\left(q, \operatorname{order}\left(P, L\right)\right), \operatorname{let}\left(A, \operatorname{Option}\left(\operatorname{Sum}\left(\operatorname{Fin}\left(4 \cdot h + 1\right), \operatorname{Fin}\left(h\right)\right)\right)\right),\\&4 \cdot h + 1 \le q + 1 \Rightarrow q + 1 \le 2^{h} \Rightarrow\\&\exists (f : L \to A), \operatorname{Injective}\left(\operatorname{lineColorProfile}\left(f\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.exists_injective_lineColorProfile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zoltán Blázsik, Zoltán Lóránt Nagy (2016). *Partition dimension of projective planes*. DOI: [10.48550/arXiv.1611.09637](https://doi.org/10.48550/arXiv.1611.09637). URL: <https://arxiv.org/abs/1611.09637v1>.

*Commentary.*

The palette A has 4h+1 primary labels, h auxiliary labels, and one fallback. All points on a common base line are possible pencil centers. The non-base lines in different pencils are disjoint.

Blázsik and Nagy use pencils on the two sides of a projective plane in Theorem 1.6 and §3. Here one side is colored by a separate finite count. For each pair whose first point is off the base, at least 4h selected pencil lines through it miss the second point. A colliding assignment is determined by its restriction to the complement of those lines. The second point sees no omitted line, so its profile determines the omitted bits. There are fewer than 2^(4h) ordered pairs and at most a 2^(-4h) fraction of assignments per pair.

A base point seeing a primary label sees a private one. In every pencil without a primary label, reserve h distinct lines for that center's binary word. The center bound also implies h ≤ q, so each pencil has enough non-base lines. All primary observations survive and the auxiliary observations distinguish the remaining base points.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.exists_injective_lineColorProfile`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.lineColorProfile`
