---
slug: ding-2026-original-indicator-mahler-order-modulus-nine
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-nine series

## Problem

Ding’s Question 5 asks for minimal 2-Mahler equations for several generating
functions. This subcase uses the original sequence from Equation (10.1) at
modulus nine. Its seeds are $a_9(0)=0$ and $a_9(1)=1$. For $n\ge1$,
$a_9(2n)=a_9(n)$ and $a_9(2n+1)=a_9(n)+a_9(n+\mathbf 1_{9\nmid a_9(n)})$.
For $A_9(x)=\sum_{n\ge0}a_9(n)x^n$, determine the least $k\ge0$ for which
$\sum_{i=0}^k p_i(x)A_9(x^{2^i})=0$ with $p_k\ne0$. The coefficients are
in $\mathbb Q[x]$ for an identity in $\mathbb Q[[x]]$, or in $\mathbb Q(x)$
for an identity in $\mathbb Q((x))$. Exhibit an operator of least order.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Issue #44911](https://github.com/the-omega-institute/trureturing/issues/44911)

| Source clause | Lean counterpart |
| --- | --- |
| Original recurrence with both seeds | `sourceSolution 9` bundles the sequence with a proof of `OriginalRecurrence 9`. |
| Ordinary generating series | `aNineSeries` is `indicatorSeries (sourceSolution 9).val`. |
| Minimal homogeneous scalar order | `ding_q5_a_nine` proves that 22 is least for `homogeneousMahlerOrders aNineSeries` and `rationalOrders aNineSeries`. Both order predicates require a nonzero last coefficient. |
| Attaining equation | `aNineOperator` supplies 23 signed maximal minors. The theorem proves the full power-series identity and the nonzero last coefficient. |

## Motivation

The modulus-eight settlement transfers coordinate independence to the scalar
dilations through an observation matrix at a common dilation. Modulus nine
calls for two degree allowances to control the binary sections of the reduced
system. [Modulus eight](ding-2026-original-indicator-mahler-order-modulus-eight.md)

## Gap

A finite coefficient test must exclude polynomial relations of arbitrary
degree. The rational-function claim concerns equations in formal Laurent
series at zero.

## Route

The normalized pairs are $(1,j)$ for $0\le j\le8$, $(3,1)$, and $(6,1)$,
with a separate seed and a divisible first-value coordinate. In Lean’s raw
ordering $R_{19}=xR_{14}$ and $R_{21}=xR_8$. Removing the two dependent
coordinates gives $V(x)=N(x)V(x^2)$ with 22 coordinates and an output row
$c(x)$ satisfying $A_9(x)=c(x)V(x)$.

Give reduced coordinates 8 and 14 a degree allowance of two, and every
other coordinate an allowance of one. If $b_i$ is the allowance at coordinate
$i$, the transition satisfies $\deg N_{ij}\le 2b_j-b_i$. The 46-column
coefficient minor tests all shifts within these allowances. For a polynomial
relation whose degrees exceed their allowances by at most $D>0$, multiply
the coefficient row by $N(x)$ and take either binary section. Each resulting
relation has excess at most $\lfloor D/2\rfloor$. Induction from the
coefficient test, reconstruction from both sections, and the nonzero
determinant of $N(x)$ give coordinate independence over $\mathbb Q[x]$.

At level $s$, observation row $i$ is
$c(x^{2^i})N(x^{2^i})\cdots N(x^{2^{s-1}})$ for $0\le i\le s$.
Sections modulo $2^{21}$ transfer coordinate independence to the common
dilation. The nonzero level-21 observation determinant then gives polynomial
independence of the first 22 scalar dilations. At level 22, deleting row $i$
and multiplying the resulting determinant by $(-1)^i$ gives the coefficient
$p_i$. The signed minors annihilate the columns, yielding the full series
identity. Clearing a common nonzero polynomial denominator preserves the
order of any equation with rational-function coefficients in formal Laurent
series.

## Falsifier

A nonzero polynomial relation among the first 22 scalar dilations would
refute minimality. A zero last minor or a nonzero coefficient in the series
obtained by applying the operator would refute attainment at order 22.

## Evidence

In the Lean ordering, the 46-column coefficient minor has determinant 62
modulo 101 and $\det N(0)=1$ modulo 101. At $x=2$ modulo 101, the level-21
observation determinant is 15 and the final transition is $N(97)$, of
determinant 51. The last operator coefficient specializes to
$15\cdot51=58$ modulo 101. The Lean proof checks these certificates against
the recurrence and proves the least order and the full operator identity.
[Theorem and certificate checks](../D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.lean) · [Certificate data](../D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.lean)

## Triage

The admission basis is `open-problem-resolution` for the tier-one homogeneous
scalar equation subcase at modulus nine. The polynomial independence of the
first 22 scalar dilations proves minimality, and the signed-minor operator
attains order 22 over both coefficient rings. Other moduli, the equations for
the other sequences, and the transcendence and algebraic-independence clauses
are outside this settlement. [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## ASSUMED-UNVERIFIED

The preregistration records dedicated GitHub and tracked-source searches that
found no exact modulus-nine settlement. Wider publication coverage and
publication priority remain unverified. [Issue #44911](https://github.com/the-omega-institute/trureturing/issues/44911)
