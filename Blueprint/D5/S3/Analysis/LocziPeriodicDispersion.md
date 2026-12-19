# The Lóczi–Ketcheson dispersion inequality

## Abstract

The string potential bound gives the Lóczi–Ketcheson dispersion inequality.

**Theorem 1.1 (The second acoustic dispersion coefficient).**

$$(r_{1} = -A \land r_{2} = 2A^{2}-3B-C) \Rightarrow r_{2} \le \frac{2}{5} \left(r_{1}\right)^{2}, A = \int_{0}^{1} p\left(x\right)^{2}\,dx, B = \int_{0}^{1} v\left(x\right)^{2}\,dx, C = \int_{0}^{1} w\left(x\right) v\left(x\right)^{2}\,dx$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/LocziPeriodicDispersion.result` (`✓ std3`). ∎

*Resolves.* `Problems/loczi-ketcheson-2026-periodic-dispersion-coefficient` (proved) by `D5/S3/Analysis/LocziPeriodicDispersion.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"loczi-ketcheson-2026-periodic-dispersion-coefficient","declaration_gid":"D5/S3/Analysis/LocziPeriodicDispersion.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lajos Lóczi and David I. Ketcheson (2026). *An arbitrary-order effective medium equation for the one-dimensional linear wave equation with periodic coefficients*. DOI: [10.48550/arXiv.2612.25594](https://doi.org/10.48550/arXiv.2612.25594). URL: <https://arxiv.org/abs/2612.25594v1>.

*Commentary.*

Let w, v and p be real functions on the real line. The density w is continuous and strictly positive with integral one over the unit interval. The potential v is one-periodic with integral zero over the same interval. At every real point v has derivative p and p has derivative 1 minus w. These identities also imply that p and w are one-periodic.

For any two real coefficients, the displayed implication uses A, B and C as defined in the display. Remark 13.5 identifies the two coefficient formulas in the normalized string coordinate. Theorem 11.9 identifies the paper's coefficients with those of the acoustic Bloch branch.

The curvature bound p prime at most one gives the estimate A squared at most five times B. On an interval of increasing potential starting at a zero of p, its slope is bounded by the square root of twice its rise. Comparing the integral of the linearized inequality with a polynomial in this square root gives a nonnegative integral. Reflection treats decreasing intervals. A compact minimum argument combines the intervals even when the zeros of p accumulate.

Integration by parts writes A as the weighted mean of v. The variance with respect to w then bounds A squared by C. Substituting the two moment inequalities into the coefficient identities gives the displayed bound.

## References

- Truth anchor: `D5/S3/Analysis/LocziPeriodicDispersion.result`
