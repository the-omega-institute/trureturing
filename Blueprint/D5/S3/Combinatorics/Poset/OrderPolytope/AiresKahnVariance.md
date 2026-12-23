# Aires–Kahn Conjecture 12.8

## Abstract

The uniform marked coordinate satisfies Aires and Kahn's order-polytope variance bound.

**Theorem 1.1 (Aires–Kahn Conjecture 12.8).**

$$\operatorname{Var}\left(\operatorname{F}\left(x\right)\right) \leq \frac{\operatorname{Win}\left(x\right) \operatorname{H}\left(x\right)(1-\operatorname{H}\left(x\right))}{2+\operatorname{Win}\left(x\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance` (`✓ std3`). ∎

*Resolves.* `Problems/aires-kahn-2025-order-polytope-variance` (proved) by `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aires-kahn-2025-order-polytope-variance","declaration_gid":"D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance","resolution_kind":"proved"} -->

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

The original events R − Q ≥ 1 − exp(−s) shrink as s increases. The logarithmic change of coordinates gives growing transformed domains. A cross-comparison puts a box of positive volume in the transformed domain at log 32 outside the domain at log 2. The box has positive weighted mass, so the deletion mass divided by the threshold-dependent exponential Jacobian factor strictly increases between those thresholds. This yields strict window moment and variance bounds under the original uniform law.

Without cross-comparisons, the three coordinate blocks factor on each slice with F(x) = t and 0 < t < 1. Affine scaling makes the conditional mean predecessor gap divided by t and the conditional mean successor gap divided by 1 − t constant in t. The slice covariance and deletion-window moment bounds both attain equality. The argument allows empty blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance`
- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowEquality](DeletionWindowEquality.md)
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope](UniformOrderPolytope.md)
