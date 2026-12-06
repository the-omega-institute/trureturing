---
bibkey: marquestrojovsky2025bonse
authors: Diego Marques, Pavel Trojovský
year: 2025
title: Asymptotic error terms in Bonse-type inequalities
doi: 10.48550/arXiv.2511.13691
url: https://arxiv.org/abs/2511.13691v1
claim: "Conjecture 2 asserts a tail-supremum expansion with constant term minus two and a strictly positive coefficient of log log m divided by log m."
strata_touched:
  - D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo
license: citation-only
triage: anchor
---

## Verified locator

The [arXiv v1 record](https://arxiv.org/abs/2511.13691v1) is the version used below.
The preprint DOI is [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691).

Equation (6.2), p. 13, defines the threshold for each integer $n\ge8$.
It is the infimum of the real $x$ with $E_n(x)>0$. The paper gives
$E_n(x)=a_n+b_n x$ and $b_n=\pi(\pi(n))\log p_{n+1}>0$, so the
threshold is $-a_n/b_n$. The prime indices begin at $p_1=2$, and
the count $\pi(t)$ includes primes equal to the real cutoff $t$.
[Equation (6.2)](https://arxiv.org/pdf/2511.13691v1#page=13)

Equation (6.4), p. 14, defines $A_m=\sup_{n\ge m}\alpha_n$ in the
extended reals, over every integer $n\ge m$, with $m\ge8$.
[Equation (6.4)](https://arxiv.org/pdf/2511.13691v1#page=14)

Section 8, p. 22, specifies $m\to\infty$ and states:

> Conjecture 2. There exists a constant $\kappa>0$ such that
>
> $$A_m=-2+\kappa\frac{\log\log m}{\log m}
>      +o\left(\frac{\log\log m}{\log m}\right).$$

[Conjecture 2](https://arxiv.org/pdf/2511.13691v1#page=22)

## Literature and scope

The preregistration covers the arXiv version history, title and DOI searches,
citing records, related work and exact repository deduplication. Those
searches found no independent published resolution of the stated asymptotic.
An indexed citing paper by Diego Marques has no accessible full text in the
sources checked. The abstract's statement that a conjecture is resolved
refers to the earlier conjecture on $\Psi(x)$. [Preregistration #40515](https://github.com/the-omega-institute/trureturing/issues/40515)

The repository derivation gives $\alpha_n\to-1$ and $A_m\to-1$.
The asserted asymptotic would imply $A_m\to-2$. Effective eventual equality
$A_m=-1$ is outside the proved scope.
