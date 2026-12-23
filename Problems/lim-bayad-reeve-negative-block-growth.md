---
slug: lim-bayad-reeve-negative-block-growth
bibkey: limbayad2026reeve
doi: null
url: https://arxiv.org/html/2612.01096v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_half_log_growth
---

# Growth of the negative block for Reeve simplices

## Problem

Lim and Bayad ask to “determine the growth of the negative block.” For each integer $d\ge3$, let $N_d$ count strictly negative coefficients of their slope polynomial $P_d$ in equation (1.5). [arXiv v1, §5, printed p. 15](https://arxiv.org/html/2612.01096v1#S5)

## Motivation

The slope polynomial controls the eventual signs at degrees where its coefficients are nonzero for each fixed dimension. The number of negative slope coefficients diverges by Corollary 4.5. The question asks how it grows with dimension. [Lim–Bayad, equations (1.3)–(1.5) and Corollary 4.5](https://arxiv.org/html/2612.01096v1)

## Gap

The parity-$d$ projection of $(t-1)t(t+1)\cdots(t+d-1)$ is a positive multiple of $P_d$. Liu–Tao–Xin's Lemma 3.4 gives the signs before projection. Combining it with the Stirling-mode estimates gives $N_d=\tfrac12\log d+O(1)$ through the projection. The cited statements do not state the parity count for $P_d$. [Liu–Tao–Xin, Lemma 3.4](https://arxiv.org/pdf/2509.17714v2#page=8) · [Kabluchko–Marynych–Sulzbach, §1.3](https://arxiv.org/abs/1609.03798v2)

## Route

Factor the difference of the two binomial polynomials in equation (1.5). For positive degrees of parity $d$, its signs come from $e_{s-3}-e_{s-1}$, where $e_j$ is the degree-$j$ coefficient of $\prod_{i=2}^{d-1}(1+t/i)$ with zero extension. The weighted subset extension identity controls successive ratios. With $L=H_{d-1}-1$, the estimates give strict negativity at allowed degrees $s\le L-1$ and strict positivity at allowed degrees $L+2\le s\le d$. Two parity-count bounds give the uniform error.

## Falsifier

A dimension $d\ge3$ for which the strict negative coefficient count of equation (1.5) differs from $(H_{d-1}-1)/2$ by more than $3/2$ would falsify the uniform bound.

## Evidence

Lean checks the exact coefficient readout, the equality with the negative count over the polynomial support, the harmonic error at most $3/2$, the logarithmic error at most $2$, and the asymptotic statement. [Preregistration #38718](https://github.com/the-omega-institute/trureturing/issues/38718) · [Formal statements](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.md)

## Triage

The growth question for the slope has a formal proof. The earlier Stirling result also gives the exact parity count $\lfloor(m_d+(d\bmod 2))/2\rfloor$, where $m_d$ is the unsigned first-kind Stirling mode in row $d$. This identity follows from the cited sign rule. The Lean proof derives the uniform estimate directly from the shifted reciprocals and parity count. Dimension-uniform estimates for the finite-height Ehrhart coefficients and the stabilization threshold are a separate question. [Finite-height question #38373](https://github.com/the-omega-institute/trureturing/issues/38373)

## ASSUMED-UNVERIFIED

Priority for the exact harmonic error is undetermined beyond the checked sources.
