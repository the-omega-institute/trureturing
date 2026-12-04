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

**Theorem 1.2 (Equality in the variance bound).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max Aires and Jeff Kahn (2025). *Balancing Extensions in Posets of Large Width*. DOI: [10.48550/arXiv.2509.11549](https://doi.org/10.48550/arXiv.2509.11549). URL: <https://arxiv.org/html/2509.11549v1#S12.E66>.

*Commentary.*

Equality in (66) holds exactly when no element incomparable with x is comparable to any element comparable with x. Equivalently, no strict predecessor of x lies below an incomparable element and no strict successor lies above one.

A cross-comparison gives a positive-volume box that enters the deletion region as the threshold increases. The resulting strict window moment bound gives strict variance inequality under the original uniform measure.

Without cross-comparisons, the three coordinate blocks factor on each interior slice. Affine scaling makes the normalized gaps constant, and the deletion moment comparison is an equality. Both arguments allow empty blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance`
- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowEquality](DeletionWindowEquality.md)
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope](UniformOrderPolytope.md)
