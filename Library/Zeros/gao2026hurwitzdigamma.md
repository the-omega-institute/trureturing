---
bibkey: gao2026hurwitzdigamma
authors: Liwen Gao
year: 2026
title: Inequalities for ζ(s) − ψ(1 − s) Related to a Conjecture of Henry
doi: 10.3390/axioms15080577
url: https://doi.org/10.3390/axioms15080577
claim: "Conjecture 2 asserts strict convexity, strict increase, a strict lower bound by s, and a best possible strict affine upper bound by the endpoint chord for ζ(s,q) − ψ(1 − s) on (0,1) for every q > 0."
strata_touched:
  - D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation
license: CC-BY-4.0
triage: anchor
---

# Inequalities for ζ(s) − ψ(1 − s) Related to a Conjecture of Henry

## Verified locator

Liwen Gao, *Axioms* 15(8) (2026), article 577. Section 4, Conjecture 2, appears on p. 10 of the publisher PDF and in the corresponding publisher XML. The XML identifies the article license as [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Publisher DOI](https://doi.org/10.3390/axioms15080577)

## Source semantics

Section 4 defines $F_q(s)=\zeta(s,q)-\psi(1-s)$ for positive real $q$ and $0<s<1$. It conjectures strict convexity and strict increase, the two strict inequalities

$$
s < F_q(s) < F_q(0)+\bigl(F_q(1^-)-F_q(0)\bigr)s,
$$

and that the affine upper bound is best possible. As in the proof of Corollary 1 for $q=1$, the endpoint notation uses the value of the defining expression at zero and the finite one-sided limit at one. The formal claim expresses optimality by requiring the chord to lie pointwise at or below every affine upper bound on $(0,1)$.

The classical Hurwitz function agrees with its Dirichlet series for $\operatorname{Re}(s)>1$ and is defined elsewhere by analytic continuation away from its pole at $s=1$. The integer shift gives
$F_{1+N^2}(1/2)=F_1(1/2)-\sum_{j=1}^{N^2} j^{-1/2}$.
For $N\in\mathbb{N}$ with $N>\max(0,F_1(1/2)-1/2)$, the sum is at least $N$, which yields $F_{1+N^2}(1/2)<1/2$. [DLMF §25.11(i)](https://dlmf.nist.gov/25.11.i) · [DLMF equation 25.11.4](https://dlmf.nist.gov/25.11.E4)
