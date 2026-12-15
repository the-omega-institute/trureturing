# The minimum in Khamseh–Safareh Problem 9.1

## Abstract

The least positive balanced leaf count admitting an avoiding three-coloring.

**Definition 1.1 (Positive leaf counts).**

$$avoidingLeafCounts = \left\{a : \mathbb{N} \mid 1 \leq a \land \exists chi \in \operatorname{Coloring}\left(a\right),\; \neg \operatorname{HasSpanningCopy}\left(chi\right)\right\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.avoidingLeafCounts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For a positive leaf count a, the host has 2a+2 vertices. A color-omitting copy there necessarily spans the host. An avoiding coloring therefore makes the Ramsey number exceed the host order.

**Theorem 1.2 (The least count is six).**

$$\operatorname{IsLeast}\left(avoidingLeafCounts, 6\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.result` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-balanced-double-star-minimum` (proved) by `D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-balanced-double-star-minimum","declaration_gid":"D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The fourteen-vertex coloring supplies membership at six. For each positive count from one through five, every coloring has an ordinary spanning copy using at most two colors.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.avoidingLeafCounts`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91.result`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion](FiveLeafExclusion.md)
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion](FourLeafExclusion.md)
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness](SixLeafWitness.md)
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases](SmallLeafCases.md)
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion](ThreeLeafExclusion.md)
