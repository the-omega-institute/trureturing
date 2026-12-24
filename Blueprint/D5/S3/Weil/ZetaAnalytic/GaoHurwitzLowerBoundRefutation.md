# A counterexample to Gao's Hurwitz zeta inequality

## Abstract

Gao's strict lower bound fails at one half for a positive integer Hurwitz parameter.

**Definition 1.1 (Gao's Conjecture 2).**

$$\begin{aligned}claim &\iff \forall q \in \mathbb{R}, 0<q \implies\\&\quad(\operatorname{StrictConvexOn}\left(I, F_{q}\right)) \land (\operatorname{StrictMonoOn}\left(I, F_{q}\right)) \land\\&\quad(\exists L \in \mathbb{R}, \lim_{s\to1^{-}} \left(F_{q}\right)\left(s\right) = L \land (\forall s \in I,\; s < \left(F_{q}\right)\left(s\right) < \operatorname{C}\left(q, L, s\right)) \land\\&\quad(\forall a \in \mathbb{R}, b \in \mathbb{R},\; ((\forall s \in I,\; \left(F_{q}\right)\left(s\right) \le a + b \cdot s) \Rightarrow (\forall s \in I,\; \operatorname{C}\left(q, L, s\right) \le a + b \cdot s))))\end{aligned}$$

*Formalization.* `D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.claim` (`✓ std3`).

*Citation.* Liwen Gao (2026). *Inequalities for ζ(s) − ψ(1 − s) Related to a Conjecture of Henry*. DOI: [10.3390/axioms15080577](https://doi.org/10.3390/axioms15080577). URL: <https://doi.org/10.3390/axioms15080577>.

*Commentary.*

For every positive real parameter q, Fq(s) = ζ(s,q) − ψ(1−s) on I = (0,1), where ζ is the classical Hurwitz zeta function and ψ is the digamma function. The Hurwitz value is obtained from the parameter r = q − m in (0,1], where m = ⌈q⌉ − 1, by subtracting the first m terms of the Dirichlet series at r. This gives the series at q for Re(s) > 1 and its analytic continuation away from s = 1.

Fq(0) uses the same expression at zero. The finite limit L is taken from the left at one. The chord C(q,L,s) is Fq(0) + (L − Fq(0))s. Best possible means that this chord is pointwise at most every affine upper bound a + bs on I.

**Theorem 1.2 (The strict lower bound fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/gao-2026-hurwitz-zeta-digamma-lower-bound` (refuted) by `D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gao-2026-hurwitz-zeta-digamma-lower-bound","declaration_gid":"D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Liwen Gao (2026). *Inequalities for ζ(s) − ψ(1 − s) Related to a Conjecture of Henry*. DOI: [10.3390/axioms15080577](https://doi.org/10.3390/axioms15080577). URL: <https://doi.org/10.3390/axioms15080577>.

*Commentary.*

At s = 1/2 and q = 1 + N² for a positive natural number N, the Hurwitz shift subtracts the sum of 1/√j for j from 1 through N² from F₁(1/2). Each summand is at least 1/N, so the sum is at least N.

Choose N > max(0, F₁(1/2) − 1/2). Then q is positive and Fq(1/2) ≤ F₁(1/2) − N < 1/2, contradicting the strict lower inequality in the conjecture.

## References

- Truth anchor: `D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.claim`
- Truth anchor: `D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result`
