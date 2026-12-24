# Integral generator representation fails at radius two and above radius three

## Abstract

At radius two and every radius at least four, each dimension at least seven has a lattice point without bounded integer generator coefficients.

**Theorem 1.1 (A lattice point with only a bounded real representation).**

$$\forall m \in \mathbb{N},\; 7 \le m \Rightarrow \left(\forall n \in \mathbb{N},\; (n = 2 \lor 4 \le n) \Rightarrow \left(\exists p \in \mathbb{Z}^{m},\; \operatorname{RealRep}\left(m, n, p\right) \land \left(\neg \operatorname{IntegerRep}\left(m, n, p\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/MehrdadIntegralZonotope.counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Navid Mehrdad (2026). *Minimum cores in lattice graphs: zonotope structure and quartic growth*. URL: <https://arxiv.org/html/2611.18633v1#S7.SS2>.

*Commentary.*

Take each nonzero primitive direction of sup norm at most n whose first nonzero coordinate is positive. Both representations require equality at every coordinate. Each coefficient is between zero and the floor of n divided by the direction’s sup norm. RealRep allows real coefficients and IntegerRep requires integer coefficients.

A supporting functional encodes four linear relations in the first seven coordinates and forces all additional coordinates to vanish on its zero set. Set q to the largest even integer at most n. The sum of three absolute values is at most n, and each pair sum is divisible by q. Since 2n < 3q, the first coordinate of every face direction is divisible by q. Half the sum of three primitive face directions has integral coordinates and first coordinate 3q/2. Translating this midpoint by the integral maximizing corner gives the desired point. Every representation fixes the contribution from the directions of nonzero height.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/MehrdadIntegralZonotope.counterexample`
