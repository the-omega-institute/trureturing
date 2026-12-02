---
bibkey: liuzhao2026solution
authors: Jun Liu and Chunyan Zhao
year: 2026
title: Solution Independence and Poisson Limits in Random K-SAT with Growing Width
doi: 10.48550/arXiv.2611.36117
url: https://arxiv.org/html/2611.36117v1#S6.SS2
claim: "Section 6.2 asks for the limiting random K-SAT solution count at finite positive N times 2 to the minus K. Theorem 2.3 gives the boundary second factorial moment and the planted Poisson free-direction law."
strata_touched:
  - D5/S3/AnalyticClosure/BinomialLocalGaussian
license: citation-only
triage: anchor
---

# Liu–Zhao's finite boundary for the random K-SAT solution count

## Verified locator

DOI 10.48550/arXiv.2611.36117. URL https://arxiv.org/html/2611.36117v1#S6.SS2.
ArXiv:2611.36117v1 was submitted on November 26, 2026 at 14:02:07 UTC. The arXiv record lists the perpetual non-exclusive arXiv deposit license. [Versioned record](https://arxiv.org/abs/2611.36117v1)

- Section 2.1, printed p. 3, chooses a uniform $K$-subset and a uniform sign pattern for each independent slot, permits repeated clauses, and allows any increasing sequence of $N$. It assumes $\lambda_N=2^N(1-2^{-K})^M\to\lambda\in(0,\infty)$. [§2.1](https://arxiv.org/pdf/2611.36117v1#page=3)
- Theorem 2.3, printed pp. 3–4, proves the finite-boundary second factorial moment $\lambda^2+\lambda(e^a-1)$ and variance $\lambda e^a$. Under fixed-root planting it proves the Poisson free-direction limit of mean $a$ and the inclusion of the resulting coordinate cube in the solution set. Lemma 3.2 gives the fixed-root distance estimates. Lemma 4.2, equation (28), bounds the sum of mismatch probabilities for each fixed flip-set size by $O_h(K^2/N)$. Lemma 5.1 gives a uniform estimate for having no free direction at one of two central roots conditioned to survive. [Theorem 2.3](https://arxiv.org/html/2611.36117v1#S2.Thmtheorem3) · [Lemma 3.2](https://arxiv.org/html/2611.36117v1#S3.Thmtheorem2) · [Lemma 4.2](https://arxiv.org/html/2611.36117v1#S4.Thmtheorem2) · [Lemma 5.1](https://arxiv.org/pdf/2611.36117v1#page=11)
- Section 6.2, printed p. 14, asks, “The main open problem is to determine the law of $X$ when $a_N\to a\in(0,\infty)$.” It identifies maximal components and joint occurrence as missing and raises the associated question of coexistence for $\lambda\ge1$. [§6.2](https://arxiv.org/html/2611.36117v1#S6.SS2) · [Printed p. 14](https://arxiv.org/pdf/2611.36117v1#page=14)

## Boundary-law proof

The dossier proves convergence to a compound Poisson count by deriving independent Poisson counts of maximal coordinate cubes. The component intensity in dimension $d$ is $\nu_d=\lambda e^{-a}a^d/(2^d d!)$. The planted mark masses are $2^d\nu_d/\lambda$, with mean $a$. Sampling a mark from the unconditioned component intensity gives a Poisson law of mean $a/2$. [Problem dossier](../../Problems/liu-zhao-2026-random-ksat-boundary-law.md) · [Issue #37191](https://github.com/the-omega-institute/trureturing/issues/37191)

## Literature comparison

- Fang et al., arXiv:2607.01671v3, October 29, 2026, §2.4 and Theorem 4, use the same clause law. Their total variation limit is ordinary Poisson for $K=\lceil(1+\varepsilon)\log_2 N\rceil$ at fixed $\varepsilon>0$, where $a_N\to0$. [Fang et al.](https://arxiv.org/pdf/2607.01671v3#page=11)
- Coja-Oghlan and Frieze, 2008, Theorem 1 and §2, sample independent literals with replacement inside clauses. For $k-\log_2 n\to\infty$ and $k-\log_2 n=o(\ln n)$ their proof gives a $\operatorname{Pois}(e^{-c})$ count at $m=2^k(n\ln2+c)$. The theorem states $1-\exp(-e^{-c})$ for the satisfiability probability. [Coja-Oghlan–Frieze](https://doi.org/10.37236/877)
- Liu, Gao and Xu, 2012, Theorem 1, use distinct variables and bracket satisfiability for $K\ge(1/2+\theta)\log_2 N$ in the relative $\pm c/\sqrt N$ window about $N\ln 2/[-\ln(1-2^{-K})]$. This window is wider than the constant-mean counting window. [Liu–Gao–Xu](https://doi.org/10.37236/1176)
- Zhao, arXiv:2611.35985v1, Theorem II.4, Theorem IV.3 and Appendix C, treats the critical count and separation in the same clause ensemble with $a_N\to0$. The exceptional components of size two in Appendix C occur in the subcritical regime with exponentially many solutions. [Zhao](https://arxiv.org/pdf/2611.35985v1)

On December 1, 2026 the arXiv record listed v1 alone. The arXiv API returned one exact-title hit. The combined random k-SAT and “logarithmic width” search returned Zhao's companion. The combined random k-SAT and “solution count” or “solution independence” search returned Liu–Zhao and a ground-state sampling paper. The compound-Poisson/random-satisfiability search and the solution-components/random-satisfiability search returned zero hits. The inspected primary sources did not contain the finite-positive-$a$ law proved in the dossier. The bounded search leaves broader priority unverified. [arXiv record](https://arxiv.org/abs/2611.36117) · [Compound-Poisson query](https://export.arxiv.org/api/query?search_query=all%3A%22compound+Poisson%22+AND+%28all%3A%22random+k-SAT%22+OR+all%3A%22random+satisfiability%22%29&max_results=20)
