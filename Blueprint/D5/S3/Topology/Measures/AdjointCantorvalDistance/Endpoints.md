# Continuity at one quarter and at the lower join

## Abstract

Continuity at the low-ratio endpoints in Problem 10.4.

**Theorem 1.1 (Continuity at one quarter).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_quarter`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_quarter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

At q=1/4, the normalized and literal centers are continuous in the Hausdorff metric. The intersection formula sends every nearby fundamental-band point into one of the quarter-range pieces. In the other direction, every fixed discrete distance persists because its coordinate is strictly negative. The upper slice has cutoff zero, with positive missing sums accumulating there via the first affine branch. Strictly surviving upper points, the recovered cutoff, and their scaled copies give local approximations to every point. Compactness upgrades these pointwise approximations to an estimate for the whole center.

**Theorem 1.2 (Continuity at the lower join q=69/250).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_lower_join`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_lower_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

Both center maps are Hausdorff continuous at q=69/250. The compact recursion bounds K(p) above by p/(1+p). At the join, the second-power candidate has strictly negative coordinate and the third-power coordinate lies strictly above that bound. The latter inequality also excludes all higher indices and the upper slice. The strict inequalities persist on an open interval about the join, where the exact center is zero together with the scales of p−p². These scales admit a uniform Lipschitz bound.

The paper gives the middle-range center formula in Theorem 6.2, records its low-ratio overlap in Remark 6.3, and classifies continuity on the open middle interval in Theorem 8.12. The local argument treats both sides of the endpoint in Problem 10.4. https://arxiv.org/html/2612.09143v1#S6.Thmtheorem2 https://arxiv.org/html/2612.09143v1#S6.Thmtheorem3 https://arxiv.org/html/2612.09143v1#S8.Thmtheorem12

## References

- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_lower_join`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.continuousAt_quarter`
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity](Continuity.md)
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection](Intersection.md)
