# Aires–Kahn Conjecture 12.8

## Abstract

The uniform marked coordinate satisfies Aires and Kahn's order-polytope variance bound.

**Theorem 1.1 (Aires–Kahn Conjecture 12.8).**

$$\operatorname{Var}\left(\operatorname{F}\left(x\right)\right) \leq \frac{\operatorname{Win}\left(x\right) \operatorname{H}\left(x\right)(1-\operatorname{H}\left(x\right))}{2+\operatorname{Win}\left(x\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max Aires and Jeff Kahn (2025). *Balancing Extensions in Posets of Large Width*. DOI: [10.48550/arXiv.2509.11549](https://doi.org/10.48550/arXiv.2509.11549). URL: <https://arxiv.org/html/2509.11549v1#S12.E66>.

*Commentary.*

Let P be any finite partially ordered set and x any element of P. Sample F from Lebesgue volume restricted to the order polytope of P and divided by the volume of that polytope. Write H(x) for the mean of F(x). Write Win(x) for the mean of R(x) minus Q(x), where Q(x) is the largest strict predecessor coordinate, with default zero, and R(x) is the smallest strict successor coordinate, with default one.

Equation (66) holds for this law. The slice covariance bound controls variance by the second moment of the insertion window. The deletion-window survival comparison bounds that second moment, and the length-biased deletion identities transfer it to the original measure.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowMoments](DeletionWindowMoments.md)
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope](UniformOrderPolytope.md)
