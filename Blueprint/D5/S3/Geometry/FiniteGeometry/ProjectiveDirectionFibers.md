# Projective Directions Over a Field of Order Four

## Abstract

The vector and projective actions over a field of order four.

**Theorem 1.1 (Rank-three projective directions and their fibers).**

$$\operatorname{card}\left(K^{3}\right) = 64 \land \left(\operatorname{card}\left(\operatorname{P}\left(K^{3}\right)\right) = 21 \land \left((\forall (p : \operatorname{P}\left(K^{3}\right)), \operatorname{card}\left(\{v \in K^{3} \setminus \{0\} \mid \pi\left(v\right) = p\}\right) = 3) \land \left((\forall (v : K^{3} \setminus \{0\}), \forall (w : K^{3} \setminus \{0\}), \exists (e : \operatorname{GL}\left(3, K\right)), e\left(v\right) = w) \land \left((\forall (p : \operatorname{P}\left(K^{3}\right)), \forall (q : \operatorname{P}\left(K^{3}\right)), \exists (g : \operatorname{GL}\left(3, K\right)), g \cdot p = q) \land \operatorname{card}\left(\operatorname{GL}\left(3, K\right)\right) = 181440\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/ProjectiveDirectionFibers.rank_three_quaternary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a finite field of order four, V the space of three coordinates over K, and P its projectivization. The map pi sends a nonzero vector to its one-dimensional span.

Each fiber is in bijection with the units of K by scaling a chosen nonzero representative. To move one nonzero vector to another, identify their one-dimensional spans by the map carrying one generator to the other and extend that map to the full space. This also acts transitively on directions. The space, projective direction and group orders use the standard finite-field counts.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/ProjectiveDirectionFibers.rank_three_quaternary`
