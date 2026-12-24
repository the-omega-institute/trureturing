---
slug: ariza-2026-odd-polynomial-schwartz-expansivity
bibkey: ariza2026schwartzexpansivity
doi: 10.48550/arXiv.2612.27181
url: https://arxiv.org/html/2612.27181v1#S6.I1.i1
triage: theorem
motivation_gids:
  - D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity
---

# Ariza's odd polynomial expansivity question

## Problem

Ariza asks whether the composition operator $C_P f=f\circ P$ on Schwartz
space is positively topologically expansive for every real polynomial
$P$ of odd degree $d\ge 3$. For every nonzero Schwartz function $f$,
Definition 2.1 requires some $m\ge 0$ with
$\sup_{n\ge 0}\|C_P^n f\|_m=\infty$. Equation (2.1) defines $\|g\|_m$ as
$\max_{0\le j\le m}\sup_{x\in\mathbb R}(1+|x|)^m|g^{(j)}(x)|$.
[Question (1)](https://arxiv.org/html/2612.27181v1#S6.I1.i1) · [Definition 2.1](https://arxiv.org/html/2612.27181v1#S2.Thmtheorem1) · [Equation (2.1)](https://arxiv.org/html/2612.27181v1#S2.E1)

## Motivation

Ariza's cubic Chebyshev example gives positive expansivity for one odd
polynomial. The question asks whether the conclusion holds uniformly
over symbols of every allowed odd degree.
[Ariza, §6(1)](https://arxiv.org/html/2612.27181v1#S6.I1.i1)

## Gap

Surjectivity alone gives preimages but does not provide convergence
of a backward orbit to a fixed point. For a polynomial with several
real preimages, a coherent selection is needed for that argument.

## Route

The degree and parity constraints are on the natural degree of $P$.
Polynomial evaluation has temperate growth, and the ratio $|P(x)|/|x|$
tends to infinity at both ends. The resulting lower growth condition
allows Mathlib's `SchwartzMap.compCLM` to construct $C_P$. Its $n$th
iterate evaluates at the $n$th forward iterate of $P$ for every natural $n$.

For $Q=P\circ P$, the degree is the odd number $d^2$ and the leading
coefficient is the positive $(d+1)$st power of the leading coefficient
of $P$. The two tails of $Q$ guarantee that every real fibre is nonempty,
and the polynomial root bound makes it finite. If $y<z$, the intermediate
value theorem gives a preimage of $z$ strictly to the right of the greatest
preimage of $y$. Hence the greatest-preimage map $r$ is strictly increasing.

For every $y$, the orbit $r^n(y)$ is monotone in one of the two weak
directions and stays in a bounded interval since $|Q(x)|>|x|$ for large
$|x|$. This includes stationary trajectories. The orbit converges to
a fixed point $t$ of $Q$, by continuity and $Q(r^{n+1}(y))=r^n(y)$.
If the first derivatives of all $f\circ Q^n$ were bounded by one constant
$M$, the mean-value inequality would give
$\|f(y)-f(t)\|\le M|r^n(y)-t|$. Taking the limit makes every value of
$f$ occur at a root of $Q-X$. The image of $f$ is therefore finite.
It is also connected, so $f$ is constant. Schwartz decay forces zero.

## Falsifier

A counterexample to the source claim would give an allowed polynomial
and a nonzero Schwartz function whose orbit is bounded in every norm
from equation (2.1). A uniform bound on the unweighted first derivatives
would already falsify the stronger derivative claim.

## Evidence

The even iterates of $C_P$ give the iterates for $Q$. For arbitrary
real $B$ and nonzero $f$, some $n$ and $x$ satisfy
$B<\|(C_P^n f)'(x)\|\le\|C_P^n f\|_1$. The last bound uses the actual
weight $1+|x|$ in the $j=1$ term of equation (2.1). Thus $m=1$ works
for every $f$, including both real-valued and complex-valued functions.
[Lean source](../D5/S3/Analysis/ArizaSchwartzExpansivity.lean)

## Triage

The affirmative theorem uses norm index one for every nonzero function
and proves the stronger pointwise derivative statement.

## ASSUMED-UNVERIFIED

Henriquez-Amador and Rojas, arXiv:2608.22450v1, Theorem 7(1), use monotone
inverse trajectories for invertible symbols under a derivative expansion
hypothesis. Their Example 2 addresses odd monomials. Literature priority
beyond the public sources screened for this question is unverified.
[Section 4](https://arxiv.org/html/2608.22450v1#S4) · [Issue #45560](https://github.com/the-omega-institute/trureturing/issues/45560)
