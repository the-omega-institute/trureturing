# Attainable fourth centered moments of positive Prony families

## Abstract

How much can the fifth scalar Prony coefficient vary with the first four fixed?

**Theorem 1.1 (The fourth centered moment and the minimum pole count).**

Lean statement: `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Konrad Schmüdgen (2020). *Ten Lectures on the Moment Problem*. DOI: [10.48550/arXiv.2008.12698](https://doi.org/10.48550/arXiv.2008.12698). URL: <https://arxiv.org/abs/2008.12698v1>.

*Commentary.*

After centering, take distinct real nodes in the open interval (−A,B), where A and B are positive. Give the nodes positive weights with unit mass and zero mean. Fix the variance v and require the third centered moment c to lie strictly between v(v/A − A) and v(B − v/B). These strict bounds imply 0 < v < AB. The attainable fourth moments form the interval from L = v² + c²/v inclusive to U = ABv + (B − A)c − ((B − A)v − c)²/(AB − v) exclusive. Every realization at L has two nodes. Interior values have a three-node realization and require at least three nodes.

The expected square of y² − (c/v)y − v equals d − L. Equality forces every node to be a root of this quadratic, and positive weights at its two interior roots give the lower endpoint. The interval-weighted square (y + A)(B − y)(y − t)², with t = ((B − A)v − c)/(AB − v), has expectation U − d. The open support and positive variance make this expectation strictly positive.

The strict bounds on c keep both roots inside the support interval. For v = 1/2 and c = 1/4, equality at d = L requires the two nodes −1/2 and 1. At (A,B) = (1/2,2) the lower skew bound is attained and the left node is excluded. At (A,B) = (1,1) the upper skew bound is attained and the right node is excluded. Positivity of A and B allows a nonconstant positive distribution of mean zero to place nodes on both sides of zero.

For interior d, shorten the support interval and use the two shortened endpoints and the corresponding t as three nodes. The positive interpolation weights preserve the first four moments. The fourth moment varies continuously from L to U along the interval deformation, so each interior d occurs with both endpoints strictly inside the original support.

Schmüdgen’s Ten Lectures on the Moment Problem gives the compact-interval positivity criterion in Theorem 3.1 and the boundary and principal representation results in Theorems 3.5 and 3.7. For degree four, the two Schur complements give d − L and U − d. The Lean proof constructs the two- and three-node representations inside the open support interval.

In Chapter 14 §14.3 of Omega Unification, take the four-clock weights w and their moments Nₖ = ∑wtᵏ. Put M = N₀, divide the weights by M, and subtract their mean x = N₁/M from each pole. Fixing N₀ through N₃ fixes M, x, v and c. The resulting interval describes N₄ = M(x⁴ + 6x²v + 4xc + d).

The reading at i uses the reweighted moments Pₖ = ∑wtᵏ/(1+t²), so Nₖ = Pₖ + Pₖ₊₂. The two scalar distributions in §14.3 with the same N₀ through N₃ give different P₀ values, 9/80 and 41/360. The attainable frequency readings require the clock interpolation equations and the visible Schur inequalities, including for a single port.

## References

- Truth anchor: `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range`
- Dependency: [D5/S3/Analytic/GoldenTomography/FinitePronyHankelReconstruction](FinitePronyHankelReconstruction.md)
