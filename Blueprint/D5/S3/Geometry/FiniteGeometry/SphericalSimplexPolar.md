# Inward Polar Duality for a Spherical Simplex

## Abstract

Point-set self-duality for a spherical simplex with unit vertices and inward facet normals.

Let E be a real inner product space and I a finite index type. A basis of unit vertices b is indexed by I. The unit inward normal n at index i is orthogonal to every other basis vector and pairs positively with the vertex at i.

**Definition 1.1 (The spherical simplex).**

$$\forall (n : E^{I}), \forall (x : E), x \in \operatorname{simplex}\left(n\right) \Leftrightarrow \left(\operatorname{norm}\left(x\right) = 1 \land (\forall (i : I), 0 \le \operatorname{inner}\left(n_{i}, x\right))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.simplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the unit sphere with all the closed inward half-spaces.

**Definition 1.2 (The inward polar).**

$$\forall (S : \operatorname{Set}\left(E\right)), \forall (y : E), y \in \operatorname{polar}\left(S\right) \Leftrightarrow \left(\operatorname{norm}\left(y\right) = 1 \land (\forall x \in S, 0 \le \operatorname{inner}\left(x, y\right))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.polar` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the unit sphere with the inner dual cone of the set.

**Theorem 1.3 (The self-polar criterion).**

$$\forall (b : \operatorname{Basis}\left(I, \mathbb{R}, E\right)), \forall (n : E^{I}), (\left((\forall (i : I), \operatorname{norm}\left(b_{i}\right) = 1) \land (\forall (i : I), \operatorname{norm}\left(n_{i}\right) = 1)\right) \land \left((\forall (i : I), \forall (j : I), j \ne i \Rightarrow \operatorname{inner}\left(n_{i}, b_{j}\right) = 0) \land (\forall (i : I), 0 < \operatorname{inner}\left(n_{i}, b_{i}\right))\right)) \Rightarrow (\operatorname{polar}\left(\operatorname{simplex}\left(n\right)\right) = \operatorname{simplex}\left(n\right) \Leftrightarrow \left((\forall (i : I), n_{i} = b_{i}) \land \operatorname{Orthonormal}\left(b\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.self_polar_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under self-duality every inward normal lies in the simplex. The facet inequalities make its basis coefficients nonnegative. Pairing with the other vertices forces those coefficients to vanish, since the vertex pairings are nonnegative. Unit norm fixes the remaining coefficient at one. The vertex basis is therefore orthonormal. Conversely, when the normals equal the vertices, expanding a point in the vertex basis gives the inward polar inequalities.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.polar`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.self_polar_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar.simplex`
