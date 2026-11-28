# Attainable fourth centered moments of positive Prony families

## Abstract

How much can the fifth scalar Prony coefficient vary with the first four fixed?

**Theorem 1.1 (The fourth centered moment and the minimum pole count).**

Lean statement: `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After centering, take distinct real nodes in the open interval (−A,B), where A and B are positive. Give the nodes positive weights with unit mass and zero mean. Fix the variance v and require the third centered moment c to lie strictly between v(v/A − A) and v(B − v/B). These strict bounds imply 0 < v < AB. The attainable fourth moments form the interval from L = v² + c²/v inclusive to U = ABv + (B − A)c − ((B − A)v − c)²/(AB − v) exclusive. Every realization at L has two nodes. Interior values have a three-node realization and require at least three nodes.

The expected square of y² − (c/v)y − v equals d − L. Equality forces every node to be a root of this quadratic, and positive weights at its two interior roots give the lower endpoint. The interval-weighted square (y + A)(B − y)(y − t)², with t = ((B − A)v − c)/(AB − v), has expectation U − d. The open support and positive variance make this expectation strictly positive.

For interior d, shorten the support interval and use the two shortened endpoints and the corresponding t as three nodes. The positive interpolation weights preserve the first four moments. The fourth moment varies continuously from L to U along the interval deformation, so each interior d occurs with both endpoints strictly inside the original support.

For Chapter 14 §14.3 of Omega Unification, divide the weights by their mass M and subtract the mean x from each pole. The ordinary fourth coefficient is M(x⁴ + 6x²v + 4xc + d). The visible Schur inequalities are additional constraints on the coupled model.

## References

- Truth anchor: `D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange.finite_prony_fourth_moment_range`
- Dependency: [D5/S3/Analytic/GoldenTomography/FinitePronyHankelReconstruction](FinitePronyHankelReconstruction.md)
