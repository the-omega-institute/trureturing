---
slug: ding-2026-original-indicator-mahler-order-modulus-eight
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator
  - D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-eight series

## Problem

Question 5 asks for minimal 2-Mahler functional equations for the generating
functions of several sequences. For the original modulus-eight subcase,
Equation (10.1) specifies $a_8(0)=0$, $a_8(1)=1$, and for each $n\ge 1$,
$a_8(2n)=a_8(n)$ and $a_8(2n+1)=a_8(n)+a_8(n+\mathbf 1_{8\nmid a_8(n)})$.
With $A_8(x)=\sum_{n\ge 0} a_8(n)x^n$, find the least $k\ge 0$ with
$\sum_{i=0}^k p_i(x)A_8(x^{2^i})=0$ and $p_k\ne 0$ for
$p_i\in\mathbb Q[x]$ in $\mathbb Q[[x]]$, or for $p_i\in\mathbb Q(x)$ in
$\mathbb Q((x))$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Issue #44887](https://github.com/the-omega-institute/trureturing/issues/44887)

| Source clause | Lean counterpart |
| --- | --- |
| Original recurrence with both seeds | `sourceSolution 8` bundles the coefficients with a proof of `OriginalRecurrence 8`. |
| Ordinary generating series | `aEightSeries` is `indicatorSeries (sourceSolution 8).val`. |
| Minimal homogeneous scalar order | `ding_q5_a_eight` proves least order 21 for polynomial coefficients in formal power series and rational-function coefficients in formal Laurent series. Both require a nonzero last coefficient. |
| Attaining equation | `aEightOperator` gives 22 signed maximal minors. The theorem proves the whole series identity and the nonvanishing last coefficient. |

## Motivation

The modulus-seven settlement uses coordinate independence and observation
at a common dilation to compute the scalar order. Modulus eight calls for
keeping track of even nonzero residues in the original digit recurrence.
[Modulus seven](ding-2026-original-indicator-mahler-order-modulus-seven.md)

## Gap

A finite coefficient test must control relations of arbitrary polynomial
degree. Rational-function coefficients require the Laurent-series
interpretation of the identity at zero.

## Route

The digit model uses a separate seed, two coordinates per nondivisible
unit orbit of a residue pair, and one divisible coordinate. For the
24 raw series $R_0,\ldots,R_{23}$ in Lean’s order, the identities
$R_{17}=xR_6$, $R_{19}=xR_{14}$ and $R_{21}=xR_{10}$ reduce the system to the
21 retained series $V$. They satisfy $V(x)=N(x)V(x^2)$ with $\deg N\le 3$.
The output takes the form $A_8(x)=c(x)V(x)$.

The 84-column coefficient test uses the columns $x^jV_i$ in shift-major
order for $j=0,1,2,3$ and $i=0,\ldots,20$. For a relation of degree at
most $D>3$, multiply its coefficient row by $N(x)$ and take even and odd
sections. Each section yields a relation of degree at most
$\lfloor(D+3)/2\rfloor<D$. Vanishing of both sections forces the product
row to vanish. The nonzero determinant of $N(x)$ forces the original row
to vanish.

At level $s$, observation row $i$ is
$c(x^{2^i})N(x^{2^i})\cdots N(x^{2^{s-1}})$ for $0\le i\le s$.
Sections modulo $2^{20}$ transfer coordinate independence to the common
dilation. The level-twenty determinant then gives polynomial independence
of the first 21 scalar dilations. The level-twenty-one observation matrix
$O_{21}$ yields the attaining coefficients $p_i=(-1)^i\det O_{21}^{\widehat i}$
by deleting row $i$. The signed minors annihilate the columns. A common
nonzero denominator preserves the order of a rational-function equation
when it is transferred to a polynomial equation.

## Falsifier

A nonzero polynomial relation among the first 21 scalar dilations would
refute the lower bound. A nonzero coefficient in the power series obtained
by applying the signed-minor operator would refute the attaining identity.

## Evidence

With rows and columns in the order used by the Lean definitions, the
84-column minor has determinant 61 modulo 101, and $\det N(0)=100$ modulo
101. At $x=2$ modulo 101 the level-twenty observation determinant is 17 and
the last transition is $N(81)$, of determinant 98. The last operator
coefficient specializes to $(-1)^{21}\cdot 17\cdot 98=51$ modulo 101. The
kernel certificates establish the nonvanishing used in the proof.
[Order theorem and certificates](../D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.lean)

## Triage

The admission basis is `open-problem-resolution` for the preregistered
tier-one subcase of Ding’s Question 5. The polynomial independence of
the first 21 scalar dilations supplies the live proof of minimality. The
signed-minor operator attains order 21 over both coefficient rings.
The settlement covers the original $a_8$ homogeneous scalar order clause.
Question 5 also asks about other series and algebraic independence relative
to the Stern generating function.
[Preregistration #44887](https://github.com/the-omega-institute/trureturing/issues/44887) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## ASSUMED-UNVERIFIED

The literature check recorded in the preregistration found no exact
modulus-eight settlement in the sources it examined. Wider publication
coverage and priority remain unverified.
[Preregistration #44887](https://github.com/the-omega-institute/trureturing/issues/44887)
