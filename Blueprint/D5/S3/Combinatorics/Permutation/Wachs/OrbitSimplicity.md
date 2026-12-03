# Incident faces from vertex coordinates

## Abstract

Coordinate charts at permutation orbit and cube vertices enumerate the incident one-dimensional faces.

At the increasing orbit point, suffix sums determine the coefficients of the adjacent-swap directions. In the signed orbit the coefficient of the smallest-coordinate flip comes from the full sum. The rearrangement inequality gives nonnegativity on the hull. The cube chart uses coordinate flips, and the product chart joins the two direction families. A chart consists of directions and a linear coordinate map. Each direction is realized by a feasible step from the base point, maps to its standard coordinate vector, and every hull displacement has nonnegative coordinates and expands in those directions. The ordinary chart has one axis for each adjacent swap, the signed chart has one additional axis for the sign flip, and the cube has one per coordinate.

**Theorem 1.1 (Incident edge count).**

$$\forall E \in Type,\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{R}, E\right)] \forall I \in Type,\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall P \in \operatorname{Set}\left(E\right),\; \forall v \in E,\; \operatorname{SimplicialAt}\left(P, v, I\right) \Rightarrow (\operatorname{Convex}\left(P\right) \Rightarrow \left(\operatorname{Finite}\left(\operatorname{EdgeAt}\left(P, v\right)\right) \land \operatorname{NatCard}\left(\operatorname{EdgeAt}\left(P, v\right)\right) = \operatorname{FintypeCard}\left(I\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity.card_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

A SimplicialAt chart C at v in P gives nonnegative coordinates on differences from v and a point along each direction. Setting all but one coordinate to zero gives an incident one-dimensional face. Every incident one-dimensional face lies along one of these axes. Convexity and the face condition force the full axis intersection with P, giving the bijection.

**Theorem 1.2 (Intrinsic dimension of a chart).**

$$\forall E \in Type,\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{R}, E\right)] \forall I \in Type,\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall P \in \operatorname{Set}\left(E\right),\; \forall v \in E,\; \operatorname{SimplicialAt}\left(P, v, I\right) \Rightarrow (\operatorname{affdim}\left(P\right) = \operatorname{FintypeCard}\left(I\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity.finrank_direction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The chart directions are linearly independent by their coordinate images. The affine-span direction is precisely their linear span, since every hull displacement expands in the directions and each direction is realized by a feasible step.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity.card_edges`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity.finrank_direction`
