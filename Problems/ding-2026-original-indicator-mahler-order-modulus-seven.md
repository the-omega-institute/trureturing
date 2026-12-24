---
slug: ding-2026-original-indicator-mahler-order-modulus-seven
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator
  - D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder.ding_q5_a_five
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-seven series

## Problem

Question 5 asks for a minimal 2-Mahler equation for the ordinary generating
series $A_7(x)=\sum_{n\ge 0}a_7(n)x^n$. Equation (10.1) specifies
$a_7(0)=0$, $a_7(1)=1$ and, for every $n\ge 1$, gives $a_7(2n)=a_7(n)$
and $a_7(2n+1)=a_7(n)+a_7(n+\mathbf 1_{7\nmid a_7(n)})$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Issue #44811](https://github.com/the-omega-institute/trureturing/issues/44811)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Original recurrence with both seeds | `sourceSolution 7` bundles the coefficients with a proof of `OriginalRecurrence 7`. |
| Ordinary generating series | `aSevenSeries` is `indicatorSeries (sourceSolution 7).val`. |
| Least homogeneous order | `ding_q5_a_seven` gives least order 16 for polynomial coefficients in formal power series and rational-function coefficients in formal Laurent series. Both conventions require a nonzero last coefficient. |
| Attaining equation | `aSevenOperator` gives the 17 signed-minor coefficients, and `ding_q5_a_seven` proves the series identity with nonzero last coefficient. |

## Motivation

Theorem 7 gives rational 2-kernel rank 16. The modulus-five order proof
provides a coordinate method for determining the modulus-seven scalar order.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7) · [Modulus five](ding-2026-original-indicator-mahler-order-modulus-five.md)

## Gap

Determining the scalar order requires controlling polynomial coefficient
relations of arbitrary degree. A rational-function equation at zero
requires the corresponding coefficient action in $\mathbb Q((x))$.

## Route

The initial coordinate records index zero. At a positive index the pair
$(u,v)$ occupies the block $r=v/u\bmod 7$ when seven does not divide $u$.
The even transition sends it to $(u,u+v)$ in block $r+1$. The odd transition
sends it to $(u+v,v)$ in block $r/(1+r)$ if $r+1\ne0$. When $r+1=0$,
the odd transition stores $u+v$ in the divisible coordinate. This
coordinate is fixed by digit zero and doubled by digit one.

The coordinate series satisfy $V(x)=(M_0+xM_1)V(x^2)$.
In a relation of degree at most $D>1$, multiplying the row by the
transition and taking even and odd sections gives relations of degree at most
$\lfloor(D+1)/2\rfloor$. The two sections determine the product row, and
its vanishing forces the original row to vanish by the nonzero transition
determinant. The 32-column degree-one coefficient test starts the descent.

At level $s$ the observation row $i$ is
$cM(x^{2^i})\cdots M(x^{2^{s-1}})$ for $0\le i\le s$, where $c$ reads the
original series. Sections modulo $2^{15}$ transfer coordinate independence
to this common dilation. The level-fifteen determinant gives independence
of the first sixteen dilations. With level-sixteen observation matrix
$O_{16}$, the 17 signed minors $p_i=(-1)^i\det O_{16}^{\widehat i}$
annihilate the observation rows. A common nonzero denominator transfers
any rational-function relation to a polynomial relation of the same order.

## Falsifier

A nonzero polynomial relation among the first sixteen scalar dilations
would refute the lower bound. A nonzero coefficient in the resulting
power series would refute the signed-minor operator identity.

## Evidence

The degree-one coefficient test uses rows $0$ through $20$, then
$22,23,24,26,27,32,36,37,39,44,48$, with columns for $V$ followed by $xV$.
Its determinant is $79$ modulo 101. At $x=2$ modulo 101 the transition
and level-fifteen observation determinants are $87$ and $23$. The last
signed minor at level sixteen is $45$ modulo 101.
[Digit model](../D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.lean) · [Coordinates](../D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.lean) · [Order theorem](../D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.lean)

## Triage

### What the settlement shows

- **Proved.** The degree-one test and parity descent give polynomial
  independence of all sixteen coordinate series.
  [Coordinate independence](../D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.lean)
- **Proved.** The original modulus-seven series has least homogeneous
  order 16 over both coefficient rings. The signed-minor coefficients
  attain the bound in the whole power series.
  [Order theorem](../D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.lean)
- **Open.** This modulus-seven proof settles one minimal-equation clause
  of Question 5. Algebraic independence relative to the Stern generating
  function remains open in this assessment.
  [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## ASSUMED-UNVERIFIED

The literature search found no exact modulus-seven order result within the
sources listed in the research issue. Search completeness and publication
priority remain unverified.
[Research issue](https://github.com/the-omega-institute/trureturing/issues/44811)
