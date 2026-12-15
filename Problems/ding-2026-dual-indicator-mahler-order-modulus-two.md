---
slug: ding-2026-dual-indicator-mahler-order-modulus-two
bibkey: ding2026metaautomatic
doi: null
url: https://arxiv.org/abs/2612.17056v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv
---

# The minimal homogeneous 2-Mahler equation for Ding’s modulus-two series

## Problem

Question 5 in Section 13 of Yubo Ding’s *Reduction and Complexity of
Meta-Automatic and Meta-Regular Sequences* asks for minimal 2-Mahler
equations for the series of $a_m$, $b_2$ and $s_{\mathrm{TM}}$, their
transcendence over $\mathbb Q(x)$, and their algebraic independence
relative to the Stern generating function. This dossier addresses the
minimal-equation clause for $b_2$. [arXiv:2612.17056v2, §13 Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [#44602](https://github.com/the-omega-institute/trureturing/issues/44602)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| $b_2(0)=0$, $b_2(1)=1$, and $b_2(2n)=b_2(n)$ | The recurrence `b 1` at modulus $2^1$. |
| $b_2(2n+1)=b_2(n)+b_2(n+1)$ when $b_2(n)$ is even, and $2b_2(n)$ otherwise | The divisibility branch of `b 1`. |
| $F(x)=\sum_{n\ge0}b_2(n)x^n$ | `modulusTwoSeries` casts every coefficient to $\mathbb Q$. |
| An order-$k$ homogeneous equation | `HasHomogeneousMahlerOrder` requires $\sum_{i=0}^k p_i(x)F(x^{2^i})=0$ in $\mathbb Q[[x]]$ with $p_i\in\mathbb Q[x]$ and $p_k\ne0$. The lower coefficients may vanish. |
| A realizing operator and the least order | `modulusTwoOperator` supplies the six coefficients and `ding_q5_modulus_two` proves that $5$ belongs to the order set and is at most every order in it. |

## Motivation

Question 4 gives a seven-dimensional rational span of binary decimations
at modulus two. The residue-block model gives a seven-coordinate digit
representation from which to derive an equation among the dilations
$F(x^{2^i})$. Minimality requires a separate independence argument for
the dilated power series.
[Question 4 dossier](ding-2026-dual-indicator-kernel-rank.md)

## Gap

The order concerns linear relations among the dilated series with
polynomial coefficients. For rational-function coefficients, interpret
the relation in $\mathbb Q((x))$ using the embedding of $\mathbb Q(x)$
at $x=0$. Multiplication by a common nonzero polynomial denominator
preserves the highest nonzero coefficient and gives a relation in
$\mathbb Q[[x]]$. The polynomial relation also holds in $\mathbb Q((x))$,
so both coefficient choices give the same least order.

## Route

Two polynomial constraints on the seven coordinate series reduce the
system to $U(x)=N(x)U(x^2)$ with five coordinates. The entries of $N$
have degree at most three and $\det N=2x^4(1+x+x^2)$. The row
$a(x)=(0,x,x,x,2x)$ gives $F(x)=a(x)U(x)$.

For a polynomial row annihilating $U(x)$ with degree bound $D$, multiply
the row by $N(x)$ and take its even and odd coefficient sections. Each
section annihilates $U(x)$ and has degree bound $\lfloor(D+3)/2\rfloor$.
The two sections determine the multiplied row, and $\det N\ne0$ makes
row multiplication injective. This descent reduces the test to degree
at most three. The twenty shifted-coordinate coefficient tests have
determinant $-98304$, so the five coordinates are polynomially linearly
independent. The section maps use the same residue-class splitting as
Chyzak, Dreyfus, Dumas and Mezzarobba, §4, Lemma 4.1. The degree bound
and the finite certificate here come from this specific system.
[*Computing solutions of linear Mahler equations*, arXiv:1612.05518v2](https://arxiv.org/pdf/1612.05518v2)

At a common level $s$, the row for $F(x^{2^i})$ is
$a(x^{2^i})N(x^{2^i})\cdots N(x^{2^{s-1}})$ for $0\le i\le s$,
with an empty product at $i=s$. Taking coefficient sections modulo
$16$ transfers independence to $U(x^{16})$. At $s=4$ the determinant
of the five rows evaluates to $6$ at $x=1$, proving independence of
the first five dilations. At $s=5$, the signed maximal minors of the
six rows give $p_i=(-1)^i\det(R_{\widehat i})$, where
$R_{\widehat i}$ deletes row $i$. They give an order-five equation
because $p_5(1)=-36$.

## Falsifier

A nonzero polynomial relation among $F(x),F(x^2),F(x^4),F(x^8),F(x^{16})$
would refute minimality. A nonzero coefficient in the series obtained
from the displayed signed-minor operator would refute that witness.

## Evidence

`D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`
proves `IsLeast (homogeneousMahlerOrders modulusTwoSeries) 5`. The proof
uses the order-five signed-minor relation and excludes all smaller
orders by polynomial independence of the first five dilations.
[Lean proof](../D5/S1/Recurrence/DingDualIndicator/MahlerOrder.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/DingDualIndicator/MahlerOrder.md)

## Triage

### What the settlement shows

The least homogeneous 2-Mahler order of the $b_2$ series is exactly five
by `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`.
The reduction, descent, and observation determinant certify this sharp
order for the fixed modulus. The minimal equations for $a_m$ and
$s_{\mathrm{TM}}$, the transcendence of all three series over
$\mathbb Q(x)$, and their algebraic independence relative to the Stern
generating function remain open in this dossier.

## ASSUMED-UNVERIFIED

Completeness of the literature search, subsequent results, and
publication priority are unverified. The Ding citation identifies the
question. The Mahler methods citation identifies the coefficient
section operation used in the proof.
