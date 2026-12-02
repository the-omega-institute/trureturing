# The cyclicity indicator for polygons is false

## Abstract

A strictly convex noncyclic pentagon exceeds Chouikha's regular pseudo-area ratio.

**Definition 1.1 (The proposed implication from noncyclicity).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; 3 \le n \Rightarrow \left(\forall v \in \operatorname{Polygon}\left(n\right),\; \operatorname{StrictlyConvexBoundary}\left(v\right) \Rightarrow \left(\left(\neg \operatorname{Cyclic}\left(v\right)\right) \Rightarrow \operatorname{ratio}\left(v\right) \le \operatorname{regularReference}\left(n\right)\right)\right))$$

*Formalization.* `D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.claim` (`✓ std3`).

*Citation.* Abd Raouf Chouikha (2026). *On a conjecture about cyclic polygons*. DOI: [10.48550/arXiv.2611.36157](https://doi.org/10.48550/arXiv.2611.36157). URL: <https://arxiv.org/abs/2611.36157v1>.

*Commentary.*

The display in Section 5, printed page 16, asks whether a noncyclic polygon has ratio at most the regular ratio for the same number of sides. The preceding prose asks whether meeting or exceeding the regular ratio suffices for cyclicity. That would require a noncyclic polygon to have ratio strictly below the regular ratio. Lean formalizes the displayed weak inequality with the restriction to injectively indexed vertices in strictly convex boundary order with either orientation. Cyclicity is the existence of a common center and radius for all Euclidean vertex distances. The ratio uses unsigned shoelace area divided by the pseudo-area from equation (1), and the regular reference is the exact trigonometric expression in equation (2), both on printed page 2.

**Theorem 1.2 (A pentagon above the regular threshold).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/chouikha-2026-cyclicity-indicator` (refuted) by `D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chouikha-2026-cyclicity-indicator","declaration_gid":"D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Abd Raouf Chouikha (2026). *On a conjecture about cyclic polygons*. DOI: [10.48550/arXiv.2611.36157](https://doi.org/10.48550/arXiv.2611.36157). URL: <https://arxiv.org/abs/2611.36157v1>.

*Commentary.*

The ordered vertices (−1,−1), (1,−1), (1,1), (0,17/12), (−1,1) satisfy the strict support condition for every directed edge. The first three vertices force squared radius 2 about the origin, and the fourth has squared distance 289/144. The perimeter is 49/6, the unsigned area is 53/12, and the pseudo-area is 125/28. Their ratio is 371/375. Using tan²(π/5) = 5 − 2√5 and √5 < 161/72, the proof bounds the square of the positive regular reference strictly below (371/375)². This strictly convex pentagon is a planar polygon in the sense of the paper. Its strict excess over the regular ratio refutes both formulations in Section 5.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.claim`
- Truth anchor: `D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result`
