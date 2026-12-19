# The Lóczi–Ketcheson dispersion inequality

## Abstract

The string potential bound gives the Lóczi–Ketcheson dispersion inequality.

**Theorem 1.1 (The second acoustic dispersion coefficient).**

$$\begin{aligned}&\forall w,v,p:\mathbb{R} \to \mathbb{R},\quad r_{1},r_{2} \in \mathbb{R},\\&A = \int_{0}^{1} p\left(x\right)^{2}\,dx,\quad B = \int_{0}^{1} v\left(x\right)^{2}\,dx,\quad C = \int_{0}^{1} w\left(x\right) v\left(x\right)^{2}\,dx,\\&(w \in L_{\mathrm{loc}}^{1}(\mathbb{R}) \land w\left(x\right)>0\,\text{a.e.} \land\\&(\forall x \in \mathbb{R}, v\left(x+1\right) = v\left(x\right) \land v'(x) = p\left(x\right)) \land \int_{0}^{1} v\left(x\right)\,dx = 0 \land\\&(\forall a,b \in \mathbb{R}, p\left(b\right)-p\left(a\right) = \int_{a}^{b} (1-w\left(x\right))\,dx) \land\\&r_{1} = -A \land r_{2} = 2A^{2}-3B-C)\\&\quad\implies r_{2} \leq \frac{2}{5} \left(r_{1}\right)^{2} \land (r_{2} = \frac{2}{5} \left(r_{1}\right)^{2} \iff w\left(x\right) = 1\,\text{a.e.})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/LocziPeriodicDispersion.result` (`✓ std3`). ∎

*Resolves.* `Problems/loczi-ketcheson-2026-periodic-dispersion-coefficient` (proved) by `D5/S3/Analysis/LocziPeriodicDispersion.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"loczi-ketcheson-2026-periodic-dispersion-coefficient","declaration_gid":"D5/S3/Analysis/LocziPeriodicDispersion.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lajos Lóczi and David I. Ketcheson (2026). *An arbitrary-order effective medium equation for the one-dimensional linear wave equation with periodic coefficients*. DOI: [10.48550/arXiv.2612.25594](https://doi.org/10.48550/arXiv.2612.25594). URL: <https://arxiv.org/abs/2612.25594v1>.

*Commentary.*

The integrals are oriented Lebesgue integrals. The primitive law makes p locally absolutely continuous and gives p prime equal to 1 minus w almost everywhere. Since p is the derivative of the periodic v, p has the same period. Integrating the primitive law over that period gives unit mass for w. The law also applies to densities with jumps, including layers.

Remark 13.5 supplies the two coefficient formulas in the normalized string coordinate. Theorem 11.9 and the extension stated immediately after it identify the coefficients with those of the acoustic Bloch branch. The formal statement takes both formulas as hypotheses.

The one-sided bound on increments of p gives the estimate A squared at most five times B. On an interval of increasing potential starting at a zero of p, its slope is bounded by the square root of twice its rise. Comparing the integral of the linearized inequality with a polynomial in this square root gives a nonnegative integral. Reflection treats decreasing intervals. A compact minimum argument combines the intervals even when the zeros of p accumulate.

Integration by parts writes A as the weighted mean of v. The variance with respect to w then bounds A squared by C, with equality only for a constant potential. The zero-mean homogeneous potential gives equality in the coefficient bound, with both coefficients zero.

## References

- Truth anchor: `D5/S3/Analysis/LocziPeriodicDispersion.result`
