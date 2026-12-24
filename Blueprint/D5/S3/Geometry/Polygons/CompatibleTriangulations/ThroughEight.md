# Compatible triangulations through eight points

## Abstract

Compatible triangulations for general-position point sets through eight points.

**Theorem 1.1 (Equal hull sizes permit a common set of triangular faces).**

$$\forall n \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{R}^{2},\; \forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{R}^{2},\; 3 \le n \Rightarrow \left(\operatorname{General}\left(p\right) \Rightarrow \left(\operatorname{General}\left(q\right) \Rightarrow \left(\operatorname{HullSize}\left(p\right) = \operatorname{HullSize}\left(q\right) \Rightarrow \left(n \le 8 \Rightarrow \left(\exists e \in \operatorname{Perm}\left(n\right),\; \operatorname{Compatible}\left(p, q, e\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight` (`✓ std3`). ∎

*Citation.* Oswin Aichholzer, Franz Aurenhammer, Ferran Hurtado, and Hannes Krasser (2003). *Towards compatible triangulations*. DOI: [10.1016/S0304-3975(02)00428-0](https://doi.org/10.1016/S0304-3975(02)00428-0). URL: <https://www.sciencedirect.com/science/article/pii/S0304397502004280>.

*Commentary.*

Point families p and q assign a planar point to each label in Fin(n). General(p) means that p is injective and no three points with distinct labels are collinear. Hull(p) consists of the labels at which a nonzero linear functional attains its maximum. HullSize(p) is the cardinality of Hull(p). The same definitions apply to q.

Perm(n) is the set of bijections on Fin(n). The family q after e assigns q(e(i)) to label i. Compatible(p,q,e) means that p and q after e have injective point assignments and the same family of triples as faces. Each triple gives a nondegenerate triangle, all labels occur, and the triangles cover the full convex hull. Within each mesh, two triangles intersect in exactly the convex hull of the points assigned to their shared labels.

A shear gives distinct horizontal coordinates while preserving the triangulation conditions. In horizontal order, sort the other labels by slope from the leftmost point. Projecting through that point gives a valid sign table with each triple at the pivot positive. The finite search enumerates all such sign tables and checks a relabelling and reflection for each one. There are 24,698 tables at size eight.

For each representative sign table, a face family is obtained by starting with a triangle, adding a hull ear or splitting a triangle, and then flipping diagonals of convex quadrilaterals. The determinant checks certify the geometric conditions for each move. When the hull sizes agree, the two lists of face families contain a common member. Undoing the label changes, reflections and shears gives the required compatible triangulations.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight`
