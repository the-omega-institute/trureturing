---
bibkey: arnhem2026wignerqcs
authors: Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre
year: 2026
title: "Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states"
doi: 10.48550/arXiv.2610.10073
url: https://arxiv.org/abs/2610.10073v1
claim: "Section XI, Eqs. (130)–(132), conjectures divergence and asymptotic linear growth of the minimum QCS over any state with fixed Wigner negativity."
strata_touched:
  - D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS
license: citation-only
triage: anchor
---

# Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states

Matthieu Arnhem, Valerio Crescimanna, Giuseppe Patera, and Stephan De Bièvre.
arXiv:2610.10073v1 [quant-ph], 7 October 2026.

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2610.10073

Source: https://arxiv.org/abs/2610.10073v1

[Versioned PDF, Section XI, printed p. 23](https://arxiv.org/pdf/2610.10073v1#page=23).

## Statement

The source defines $\alpha=(q+ip)/\sqrt{2}$ in Section II and normalizes
$\int W(\alpha)d^2\alpha=1$. Equation (6) gives the Wigner transform in
the position basis with factor $1/\pi$. With $w=W/2$ one has
$\int w(q,p)dq\,dp=1$. The quantity in Eq. (33) is
$\mathcal N(\rho)=\frac12\int |W(q,p)|dq\,dp=\int|w(q,p)|dq\,dp$.

Equation (40) defines the squared QCS as
$$
\mathcal C(\rho)^2 =
\frac{\operatorname{Tr}([\rho,\hat q][\hat q,\rho])
+\operatorname{Tr}([\rho,\hat p][\hat p,\rho])}{2\operatorname{Tr}(\rho^2)}.
$$

Section XI, p. 23 states:

> More generally, we formulate the following conjecture. Let

$$
\mathcal C(N)=\min_{\rho,\,\mathcal N(\rho)=N}\mathcal C(\rho)\tag{130}
$$

> this is the smallest quadrature coherence scale (and hence the largest coherence time) of any state with a fixed Wigner negativity N. Then

$$
\lim_{N\to+\infty}\mathcal C(N)=+\infty.\tag{131}
$$

> More precisely, one may expect that, as for the Fock states and the optimal cubic Gaussian states

$$
\mathcal C(N)\sim N,\tag{132}
$$

> for large N.

The setup is a single mode. The unrestricted conjecture places no common
energy or rank bound and no purity constraint on the states.

## Search and scope

The source and literature selection are documented in [#35798](https://github.com/the-omega-institute/trureturing/issues/35798).
The bounded search covered the exact title, fixed-negativity and QCS terminology,
citation indexes, and the repository. No settlement of this unrestricted
conjecture was found in that scope. The cited
[Hertz–De Bièvre work](https://arxiv.org/abs/1909.05025) supplies QCS and
thermal-state identities. [Kenfack–Życzkowski](https://arxiv.org/abs/quant-ph/0406015)
give Fock Wigner formulas and numerical behavior.
[de Boer et al.](https://arxiv.org/abs/2412.19698v3) concerns Wigner majorization.
The other repository issue for the arXiv identifier, #22488, treats a different conjecture.
