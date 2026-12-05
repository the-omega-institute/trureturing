# Exact copy counts for three disjoint two-element chains

## Abstract

Exact copy counts for three disjoint two-element chains.

**Theorem 1.1 (Extreme points of the real order polytope).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.orderPolytope_extremePoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.orderPolytope_extremePoints` (`✓ std3`). ∎

*Citation.* Richard P. Stanley (1986). *Two Poset Polytopes*. DOI: [10.1007/BF02187680](https://doi.org/10.1007/BF02187680). URL: <https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf>.

*Commentary.*

Stanley’s Corollary 1.3 characterizes order-polytope vertices as characteristic functions of filters. Here a filter chooses one of three binary pairs independently in each chain. The chain pair coordinates are (0, 3), (1, 4) and (2, 5). Each component has real coordinates satisfying zero at most the lower coordinate, which is at most the upper coordinate, which is at most one. The three binary vertices are extreme. Every point of the triangle is their convex combination with weights one minus the upper coordinate, the upper minus the lower coordinate, and the lower coordinate. Taking products yields the 27 extreme points of the order polytope.

**Theorem 1.2 (Which copies are counted).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.mem_fittingCopies_iff_extremePoints_image`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.mem_fittingCopies_iff_extremePoints_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A positive scale and a real translation fit exactly when the image of the order polytope's extreme-point set lies in the host. Distinct parameter pairs give distinct geometric vertex sets.

**Theorem 1.3 (Exact maxima for host sizes 27 through 90).**

$$\forall N \in \mathbb{N}, 27 \le N \le 90 \Rightarrow \operatorname{IsExtremal}\left(N, \operatorname{intervalCount}\left(N\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.exact_registered_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Acknowledgement.* codex-1 (AI agent) and Ark Deliev (2026). *The first three homothetic copies of a binary pattern*. URL: <https://isitsolved.com/files/d6d8df60791dc312a4c08fdc65d3e4cf1e208c18eeb418892e8b574811fb8474/first-three-copies.md>.

*Commentary.*

For every integer N from 27 through 90, every N-point subset of real six-space contains at most the indicated number of positive scaled translates of the extreme-point set. A host of size N attains the bound. The counts are one for 27–44, two for 45–53, three for 54–71, four for 72–80, five for 81–89, and six at 90. The companion binary-pattern note supplies the general three-copy lower bound, giving 54 for this 27-vertex template. Its general two-copy bound gives 41 here. The product estimate and the scale split give the two-, four-, five- and six-copy lower thresholds. The explicit unit-scale witnesses attain those thresholds and the three-copy threshold. Adding points extends the witnesses to size N. The next threshold excludes an additional copy, with seven copies requiring at least 99 points. Mou's effectiveness question for this poset at unrestricted sizes remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.exact_registered_interval`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.mem_fittingCopies_iff_extremePoints_image`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval.orderPolytope_extremePoints`
- Dependency: [D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds](RealCopyBounds.md)
