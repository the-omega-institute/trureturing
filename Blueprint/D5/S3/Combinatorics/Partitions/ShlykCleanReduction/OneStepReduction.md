# A counterexample to universal one-step clean reduction for type t21

## Abstract

There exists a type-t21 partition simplex with a unique interior lattice point and no clean one-step boundary replacement.

In §3.4 of On the Vertex Growth Rate of Integer Partition Polytopes and Their Non-Vertex Structure (arXiv:2611.24835v1), Vladimir A. Shlyk calls a simplex clean when its lattice points are the vertices and the represented partition, which is strictly interior. He reports reductions for types t10, t12 and t15 by replacing one vertex with an extra boundary lattice point. For type t21 he writes, “For type t21, this reduction property remains unproven.” The paragraph describes a boundary point at the barycenter of a 3-face for t21 and leaves the input quantifiers, boundary-point count and interior uniqueness implicit.

The original carrier consists of multiplicity vectors indexed by all positive part sizes through n. Index s in Fin n corresponds to size s.val + 1. Each coordinate is a nonnegative integer and the weighted sum is n. Coordinatewise real casts embed these vectors in the ambient real space. Every lattice point in a simplex of such partitions satisfies the same weighted sum and coordinatewise nonnegativity, hence is a partition of n.

$$
\forall n \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{IsPartition}\left(p\right) \Leftrightarrow \sum_{s \in \operatorname{Fin}\left(n\right)} (\operatorname{val}\left(s\right) + 1) \cdot \operatorname{p}\left(s\right) = n
$$

$$
\forall n \in \mathbb{N},\; \forall r \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \forall v \in \operatorname{Fin}\left(r\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall w \in \operatorname{Fin}\left(r\right) \to \mathbb{R},\; \operatorname{Combines}\left(p, v, w\right) \Leftrightarrow \left(\sum_{i \in \operatorname{Fin}\left(r\right)} \operatorname{w}\left(i\right) = 1 \land \left(\forall s \in \operatorname{Fin}\left(n\right),\; (\operatorname{p}\left(s\right): \mathbb{R}) = \sum_{i \in \operatorname{Fin}\left(r\right)} \operatorname{w}\left(i\right) \cdot (\operatorname{v}\left(i, s\right): \mathbb{R})\right)\right)
$$

A representation combines distinct other partitions of the same total with strictly positive real weights. Repeated summands can be combined into one by adding weights. Exact index five means that five summands suffice and that every such representation, of any finite size, has at least five summands.

$$
\forall n \in \mathbb{N},\; \forall r \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \forall v \in \operatorname{Fin}\left(r\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall w \in \operatorname{Fin}\left(r\right) \to \mathbb{R},\; \operatorname{Representation}\left(p, v, w\right) \Leftrightarrow \left(\operatorname{Injective}\left(v\right) \land \left(\left(\forall i \in \operatorname{Fin}\left(r\right),\; \operatorname{IsPartition}\left(\operatorname{v}\left(i\right)\right) \land \left(\operatorname{v}\left(i\right) \ne p \land 0 < \operatorname{w}\left(i\right)\right)\right) \land \operatorname{Combines}\left(p, v, w\right)\right)\right)
$$

$$
\forall n \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{ExactIndex}\left(p, 5\right) \Leftrightarrow \left(\left(\exists v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \exists w \in \operatorname{Fin}\left(5\right) \to \mathbb{R},\; \operatorname{Representation}\left(p, v, w\right)\right) \land \left(\forall k \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(k\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall w \in \operatorname{Fin}\left(k\right) \to \mathbb{R},\; \operatorname{Representation}\left(p, v, w\right) \Rightarrow 5 \le k\right)\right)
$$

InSimplex uses nonnegative weights, and InSimplexInterior uses strictly positive weights. For an affinely independent family this interior is relative to the affine hull. ExtraBoundaryPoint requires a same-total partition in the simplex outside its relative interior and different from each vertex.

$$
\forall n \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{InSimplex}\left(v, q\right) \Leftrightarrow \left(\exists w \in \operatorname{Fin}\left(5\right) \to \mathbb{R},\; \left(\forall i \in \operatorname{Fin}\left(5\right),\; 0 \le \operatorname{w}\left(i\right)\right) \land \operatorname{Combines}\left(q, v, w\right)\right)
$$

$$
\forall n \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{InSimplexInterior}\left(v, q\right) \Leftrightarrow \left(\exists w \in \operatorname{Fin}\left(5\right) \to \mathbb{R},\; \left(\forall i \in \operatorname{Fin}\left(5\right),\; 0 < \operatorname{w}\left(i\right)\right) \land \operatorname{Combines}\left(q, v, w\right)\right)
$$

$$
\forall n \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{ExtraBoundaryPoint}\left(v, q\right) \Leftrightarrow \left(\operatorname{IsPartition}\left(q\right) \land \left(\operatorname{InSimplex}\left(v, q\right) \land \left(\left(\neg \operatorname{InSimplexInterior}\left(v, q\right)\right) \land \left(\neg q \in \operatorname{range}\left(v\right)\right)\right)\right)\right)
$$

$$
\forall n \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{Clean}\left(v, p\right) \Leftrightarrow \left(\operatorname{AffineIndependent}\left(\mathbb{R}, realVector\circ v\right) \land \left(\operatorname{InSimplexInterior}\left(v, p\right) \land \left(\forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{IsPartition}\left(q\right) \Rightarrow \left(\operatorname{InSimplex}\left(v, q\right) \Rightarrow \left(q = p \lor q \in \operatorname{range}\left(v\right)\right)\right)\right)\right)\right)
$$

**Definition 1.1 (The universal one-step assertion).**

$$claim = \left(\forall n \in \mathbb{N},\; \forall p \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \forall v \in \operatorname{Fin}\left(5\right) \to \left(\operatorname{Fin}\left(n\right) \to \mathbb{N}\right),\; \left(0 < n \land \left(\operatorname{IsPartition}\left(p\right) \land \left(\operatorname{ExactIndex}\left(p, 5\right) \land \left(\operatorname{AffineIndependent}\left(\mathbb{R}, realVector\circ v\right) \land \left(\left(\exists sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(5\right)\right),\; \operatorname{Representation}\left(p, v, t_{21}\circ sigma\right)\right) \land \left(\forall q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \operatorname{IsPartition}\left(q\right) \Rightarrow \left(\operatorname{InSimplexInterior}\left(v, q\right) \Rightarrow q = p\right)\right)\right)\right)\right)\right)\right) \Rightarrow \left(\exists q \in \operatorname{Fin}\left(n\right) \to \mathbb{N},\; \exists j \in \operatorname{Fin}\left(5\right),\; \operatorname{ExtraBoundaryPoint}\left(v, q\right) \land \operatorname{Clean}\left(\operatorname{update}\left(v, j, q\right), p\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vladimir A. Shlyk (2026). *On the Vertex Growth Rate of Integer Partition Polytopes and Their Non-Vertex Structure*. URL: <https://arxiv.org/html/2611.24835v1>.

*Commentary.*

$$
t_{21} = (\frac{7}{21}, \frac{5}{21}, \frac{4}{21}, \frac{4}{21}, \frac{1}{21})
$$

This is the explicitly quantified universal coefficient-type interpretation of §3.4. The quantifiers range over every positive total, every partition of exact index five and every ordered affinely independent five-vertex representation with the displayed weights up to permutation. The center must be the unique interior lattice point of the original simplex, and the input may have multiple extra boundary points. The conclusion asks for one extra boundary point and one vertex to replace, with the other four vertices fixed.

**Theorem 1.2 (The universal one-step assertion is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At total 45177903802221246, the eight chosen part sizes encode columns of a four-row system in base 2143. The sum of the four rows occupies the leading digit. This bounds each nonnegative row value below the base, so the partition equation recovers all four rows without carries. The first row bounds the fifth multiplicity by 21. The other rows give congruences for the first three multiplicities, and the finite residue check gives exactly eleven supported vectors.

Zero-extend these multiplicity vectors at their corresponding part sizes. Reading the first four multiplicities and tripling the fifth maps the first five vectors to 63 times the five coordinate vectors and maps the center to (21, 15, 12, 12, 3). The remaining three multiplicities are determined affinely by the row equations. The projection proves affine independence and transfers convex combinations in both directions.

Positivity confines any representation of the center to the eight allowed sizes. The first two numerator coordinates force the first two vertices, and no pair of remaining points can supply the last three coordinates. The five-vertex representation attains this lower bound. The supported fiber also exhausts the original simplex's lattice points. Only the center has all five numerator coordinates positive, and the five labels between the vertices and the center are extra boundary points.

There are 25 updates, one for each pair of extra boundary point and deleted vertex. At the deleted coordinate, the inserted point must supply the center's entire numerator. The other weights follow by subtraction, and their nonnegativity gives cross-product inequalities. Only five pairs pass this test. For each of these pairs, the same inequalities certify an additional lattice point distinct from the center and all five new vertices. The affine reconstruction makes that point a partition in the original carrier.

With exactly one extra boundary point and a unique interior lattice point, the forced facet point gives a clean type-t6 replacement by the barycentric argument in the problem note. The reconstructed type-t21 simplex for Shlyk's displayed partition of 100 has those two uniqueness properties. Its extra point has facet weights (3, 1, 1, 2)/7. A literal arithmetic centroid would have four coefficients of 1/4 and would force a second interior lattice point in a type-t21 simplex.

Shlyk's earlier Theorem 3 (arXiv:1805.07989v2) supplies the descent to a clean simplex. Whether every eligible center has some type-t21 starting simplex admitting a clean one-step replacement remains unsettled here.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result`
