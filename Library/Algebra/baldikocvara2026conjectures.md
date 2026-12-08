---
bibkey: baldikocvara2026conjectures
authors: Lorenzo Baldi and Michal Kočvara
year: 2026
title: "Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming"
doi: 10.48550/arXiv.2612.07255
url: https://arxiv.org/abs/2612.07255v1
claim: "Conjecture 3 proposes a family-dependent polynomial upper bound for full weighted SOS degree in the inverse normalized boundary Hessian margin."
strata_touched:
  - D5/S3/QuadraticForms/PutinarDegree/BoxFamily
  - D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin
  - D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample
license: citation-only
triage: anchor
---

# Conjectures in real algebra and polynomial optimization

## Verified locator

DOI 10.48550/arXiv.2612.07255

https://arxiv.org/abs/2612.07255v1

[Version 1 primary text](https://arxiv.org/pdf/2612.07255v1), dated 4 December 2026, §2.1, pp. 3–5, and §2.4, p. 8. The versioned abstract record identifies both authors, the title, the DOI and the v1 submission. The source uses the arXiv nonexclusive distribution license.

## Source statement

Conjecture 3, §2.4, p. 8:

> For $\varepsilon > 0$, consider a one-parameter family of polynomials $f^{(\varepsilon)}$, nonnegative on $S(g)$ and satisfying the BHC, such that $\lim_{\varepsilon\to0}\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)=+\infty$. Then there exists $a>0$ depending on the family such that $\operatorname{sosdeg}_g(f^{(\varepsilon)})=O(\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a)$ as $\varepsilon\to0$.

The subsequent sentence specifies proposed optimal exponents for individual numerical problems. The general family assertion is the target here.

## Mathematical scope

Section 2.1 defines $Q(g)=\Sigma+\sum_i\Sigma g_i$, with $\Sigma$ the cone of real polynomial sums of squares and $S(g)$ defined by all generator inequalities. The Archimedean condition is equivalently the existence of a member of $Q(g)$ with compact nonnegative superlevel set. With the unweighted generator $g_0=1$, $Q_d(g)$ bounds the degree of each complete weighted summand $\sigma_i g_i$ by $d$, and $\operatorname{sosdeg}_g$ is the least such natural $d$.

Definition 1 requires, at every feasible zero, an active subset with linearly independent gradients, strictly positive stationarity multipliers, and positive definite Lagrangian Hessian on the orthogonal complement of the selected gradients. The normalized margin is the minimum of one and the minimum over feasible zeros of the maximum over admissible subsets of the minimum of four quantities. These are the smallest singular value of the active-gradient matrix, the minimum positive multiplier divided by the collected coefficient norm, the smallest tangent Hessian eigenvalue divided by that norm, and the minimum inactive slack. Empty minima are positive infinity and the empty maximum is zero. The conditioning is the reciprocal of this margin.

The box construction uses the fixed generators $1-x^2,1-y^2,z(1-z)$ and
$$
F_{\varepsilon,\delta}=\varepsilon(1-z)^2(x^2+y^2)+z(1-z)+z^2((1-x^2)(1-y^2)+\delta).
$$
For positive parameters the feasible zero and admissible pair are unique. All local extrema in the margin are over nonempty sets of values. The box-specific real-valued margin therefore uses the paper's exact normalization without needing extended-real empty-set conventions.

The polynomial has a finite SOS certificate for ε ≥ 0 and δ > 0. The box-specific counterexample uses a choice of positive shifts from an independent fixed-degree compactness obstruction, with no requirement of parameter continuity in the printed conjecture. Adjacent non-stability and SOS degree results are discussed in §2.1, including Baldi–Slot. The independent proof here uses the square corner mixed derivative, interpolation compactness, restriction and exponential dominance. [Baldi–Slot, arXiv:2302.12558](https://arxiv.org/abs/2302.12558)

The bounded literature search recorded with [issue #41712](https://github.com/the-omega-institute/trureturing/issues/41712) covered the identifier, Conjecture 3, title, authors and follow-ups, together with repository issue, PR and source searches. It found adjacent degree obstructions and no exact prior resolution within that scope. Global priority and exhaustive coverage remain unverified.
