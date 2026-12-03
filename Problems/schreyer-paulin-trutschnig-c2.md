---
slug: schreyer-paulin-trutschnig-c2
bibkey: schreyer2017exactregion
doi: 10.48550/arXiv.1502.04620
url: https://arxiv.org/abs/1502.04620v2
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result
---

# An extreme-value copula refutes the upper inequality in (C2)

## Problem

Schreyer, Paulin and Trutschnig state in Section 6, printed p. 18 of arXiv:1502.04620v2:

> (C2) Conjectured inequality for $A\in\mathcal C_{\rm ev}$: $L_{\rm ev}(\tau)\le\rho\le R_{\rm ev}(\tau)$, where $L_{\rm ev}(\tau)=3\tau/(2+\tau)$ and $R_{\rm ev}(\tau)=3\tau/(2+\tau^3)-(1-\tau)^2\tau^4/3$.

Here $\tau$ and $\rho$ refer to the same bivariate extreme-value copula. The formal claim is the upper inequality for all such copulas. [Versioned paper](https://arxiv.org/pdf/1502.04620v2#page=18)

## Motivation

Mroz and Trutschnig prove the lower inequality in Theorem 3.3 and discuss upper bounds in Section 4. The six-clock law supplies an exact point above the conjectured ceiling. [Mroz–Trutschnig](https://arxiv.org/pdf/1811.02256v1)

## Gap

The conjecture concerns a probability law. Both correlations must be computed from that law, including probability mass on curves where the same clock generates both coordinates.

## Route

Let $E_1,\ldots,E_6$ be independent unit-rate exponential variables. The positive weight pairs are
$(119/150,1/150),(58/375,2/375),(4/125,1/125),(1/125,4/125),(2/375,58/375),(1/150,119/150)$.
Each column sums to one. The law $\mu$ is the pushforward under
$U=\exp(-\min_i E_i/a_i)$ and $V=\exp(-\min_i E_i/b_i)$.
Its CDF on the unit square is $C(u,v)=\prod_i\min(u^{a_i},v^{b_i})$.
The marginal CDFs are uniform and $C(u^r,v^r)=C(u,v)^r$ for $r>0$, including the boundary.

For two independent draws, pool the two clock times at each index by taking their minimum. The resulting times are independent rate-two exponentials. Their winning copy labels are independent fair bits, independent of the pooled times. The labels at the coordinate minima agree with probability one when the index is shared and one half otherwise. Ties have probability zero, so signed concordance equals the probability of a shared winner. The contribution at index $i$ is $1/(1+\sum_{j\ne i}\max(a_j/a_i,b_j/b_i))$.

The paper writes Kendall's tau as $4\int C\,d\mu-1$ in equation (1). For independent draws with continuous margins, either concordant order has probability $\int C\,d\mu$ by Fubini and exchangeability. The underlying Kendall statistic in Lean is signed concordance. The preceding equivalence explains its identification with equation (1). Lean uses equation (2) directly for Spearman's rho, $12\int uv\,d\mu-3$. Integrating the joint CDF over the unit square gives the same product moment by the uniform margins. The logarithmic substitution reduces it to $\int_0^1 (1+A(t))^{-2}dt$, with $A(t)=\sum_i\max(a_i t,b_i(1-t))$. Integrating on the seven affine intervals gives $29621183/116341137$.

## Falsifier

The exact correlations are $\tau=334/9065$ and $\rho=2143595/38780379$. Their gap over $3\tau/2$ is $2718796/351544135635>0$. For this $\tau\in(0,1)$ the conjectured upper bound is strictly smaller than $3\tau/2$.

## Evidence

The Lean proof constructs $\mu$ as a measure on the real plane and verifies both uniform coordinate pushforwards, the positive-exponent max-stability identity, and both exact correlations. The public result is the negation of the universal upper bound. The CDF substitutions are adapted from Marcus Rockel's Apache-2.0 implementation. [Pinned source](https://github.com/Corrram/copula/blob/fe53ea2f3e6af41da8541e7d0aa2edc38ed0dcc8/Copula/ExtremeValue/PickandsSpearman.lean)

## Triage

### What the settlement shows

- **Proved.** The upper inequality in (C2) fails. The same witness exceeds the $3\tau/2$ branch of the Hutchinson–Lai upper bound reproduced by Mroz and Trutschnig.
- **Mechanism.** A shared winning clock affects signed concordance, while the CDF and its affine spectral segments determine the Spearman moment. The calculation includes the shared-clock contribution across the entire probability law.
- **Open.** The sharp upper boundary for the extreme-value class remains open here.

## ASSUMED-UNVERIFIED

Hürlimann's proof of the proposed upper bound and the suggested compactness gap in Theorem 4.1 remain unverified. Priority for the counterexample remains unresolved. [Hürlimann abstract](https://ideas.repec.org/a/eee/stapro/v61y2003i2p191-198.html) · [Mroz–Trutschnig, pp. 1–2](https://arxiv.org/pdf/1811.02256v1)
