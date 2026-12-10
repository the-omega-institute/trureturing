# Pointwise convergence of convex derivatives at an interior point

## Abstract

Pointwise convergence of eventually convex real functions controls their derivatives at a fixed interior point.

**Theorem 1.1 (Convergence of ordinary derivatives).**

Lean statement: `D5/S3/Analytic/Convexity/PointwiseDerivativeLimit.tendsto_deriv_of_convexOn`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/PointwiseDerivativeLimit.tendsto_deriv_of_convexOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix x in the interior of a real set S and take any indexed filter. Suppose the family is eventually both convex on S and differentiable at x. If it converges pointwise on S to a function differentiable at x, its ordinary derivatives at x converge along the same filter to the ordinary derivative of the limit at x.

For any open interval around the limiting derivative, choose one fixed secant on each side of x with slopes inside the corresponding strict bounds. Differentiability of the limit and interior membership supply these secants. Pointwise convergence at x and the two outer endpoints preserves those strict bounds eventually. Convexity places the indexed derivative between the two indexed secants, so it eventually belongs to the given interval.

This is a local real-variable form of the secant argument behind R. Tyrrell Rockafellar, Convex Analysis, Princeton University Press, 1970, Theorem 25.7. That theorem concerns sequences of convex functions differentiable on an open convex set and gives uniform gradient convergence on compact subsets. The precise source for the fixed-point form with arbitrary filters and eventual hypotheses is issue 42602. https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf https://github.com/the-omega-institute/trureturing/issues/42602

In Appendix H, take the indexed function of t to be log Tr(X_A^(t alpha)) minus log Tr(X_A^alpha), with the moving order alpha. Use S=(1/2,2) and x=1. The rescaled log power trace is eventually convex on S and differentiable at 1. The trace limit gives pointwise convergence to minus log t on S. The derivative of minus log t at 1 is minus one, so the derivatives of the rescaled log power traces at 1 converge to minus one along the same filter. https://github.com/the-omega-institute/trureturing-books/issues/9576

## References

- Truth anchor: `D5/S3/Analytic/Convexity/PointwiseDerivativeLimit.tendsto_deriv_of_convexOn`
