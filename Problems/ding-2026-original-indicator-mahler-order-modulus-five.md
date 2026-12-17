---
slug: ding-2026-original-indicator-mahler-order-modulus-five
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-five series

## Problem

The modulus-five clause of Question 5 asks for a minimal 2-Mahler
equation for the ordinary generating series $A_5(x)=\sum_{n\ge 0}a_5(n)x^n$.
Equation (10.1) gives $a_5(0)=0$, $a_5(1)=1$, and for $n\ge 1$
gives $a_5(2n)=a_5(n)$ and
$a_5(2n+1)=a_5(n)+a_5(n+\mathbf 1_{5\nmid a_5(n)})$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Issue #44741](https://github.com/the-omega-institute/trureturing/issues/44741)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Original sequence | `aFive` uses the published seeds and the modulus-five nondivisibility indicator. |
| Generating series | `aFiveSeries` has coefficient $a_5(n)$ cast to $\mathbb Q$. |
| Minimal equation | `ding_q5_a_five` asserts least order 12 with polynomial coefficients in formal power series and rational-function coefficients in formal Laurent series. Each order requires a nonzero coefficient at the last dilation. |
| Attaining operator | `aFiveOperator` gives the signed minors and the same theorem proves the whole-series identity and nonzero top coefficient. |

## Motivation

Theorem 7 gives rational 2-kernel rank twelve. The scalar order also
depends on relations with coefficients in $\mathbb Q(x)$ among the
coordinate series. [Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7)

## Gap

The published rank gives a dimension for a digit representation.
Excluding scalar equations of lower order requires controlling arbitrary
degrees of polynomial coefficients. For rational coefficients the
identity is interpreted in $\mathbb Q((x))$ at zero.

## Route

At a positive index, the state stores the consecutive pair $(u,v)$ in
the block indexed by $r=v/u\bmod 5$ when $u$ is a unit modulo five.
The even child is $(u,u+v)$ in block $r+1\bmod 5$. The odd child is
$(u+v,v)$ with ratio $r/(1+r)\bmod 5$ when the sum is a unit.
When $r=4$ the odd child enters the divisible coordinate with value
$u+v$. The divisible coordinate preserves its value on digit zero
and doubles it on digit one. The zero-index seed stays in the initial slot on
digit zero and enters the block for $(1,1)$ on digit one.

With the output row $c$ selecting the five active first entries
and the divisible entry, the digit coefficients give
$A_5(x)=cV(x)$ and $V(x)=M(x)V(x^2)$, where $M(x)=M_0+xM_1$.
The determinant of $M(0)$ is 1. The 24 coefficient columns are the
twelve components of $V(x)$ followed by those of $xV(x)$.
Their samples at $0,\ldots,16,18,20,21,23,24,25,32$, in that order,
give determinant $976562500$.

Multiplication by $M(x)$ followed by even and odd sections takes
any relation of degree at most $D>1$ to relations of degree at most
$\lfloor(D+1)/2\rfloor<D$. The sections recover the product row,
and the adjugate makes multiplication by $M(x)$ injective.
Consequently the coefficient determinant proves independence in
every degree. Clearing a common denominator transfers independence
to rational functions.

At level $s$, row $i$ of $O_s(x)$ is
$cM(x^{2^i})\cdots M(x^{2^{s-1}})$, with final row $c$.
Sections modulo $2^{11}$ preserve coordinate independence at the
common dilation. The determinant of $O_{11}(2)$ is $53\bmod 101$,
so the first twelve scalar dilations are independent. Put
$p_i(x)=(-1)^i\det O_{12}^{\widehat i}(x)$ by deleting row $i$.
The operator is $\sum_{i=0}^{12}p_i(x)T^i$, where
$Tf(x)=f(x^2)$. The top coefficient is
$\det O_{11}(x)\det M(x^{2048})$. At $x=2$ the factors are
$53$ and $26$ modulo $101$, giving $65$ modulo $101$.

## Falsifier

A nonzero polynomial relation among the first twelve scalar dilations
would refute the lower bound. Any nonzero coefficient in the signed-minor
operator applied to the generating series would refute the proposed
attaining identity.

## Evidence

The digit laws apply to every natural index, including the zero and
one seeds. The recurrence gives the values
$1,1,2,1,3,2,3,1,4,3,5$ at indices $1$ through $11$, so $11$ is
the first positive index with a value divisible by five. The integer
coefficient determinant and the two finite-field
evaluations certify independence and a nonzero top coefficient.
[Digit model](../D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.lean) · [Coordinates](../D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.lean) · [Order theorem](../D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder.lean)

## Triage

### What the settlement shows

- **Proved.** The degree-one determinant and parity descent exclude a
  rational coordinate relation, hence a proper rational linear quotient
  of these twelve coordinates. The polynomial assertion is
  `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.independent_coordinates`.
  [Coordinate independence](../D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.lean)
- **Proved.** Order 12 is sharp over $\mathbb Q(x)$. The same signed
  minors give an attaining equation over $\mathbb Q[x]$ through
  `D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder.ding_q5_a_five`.
  [Order theorem](../D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder.lean)
- **Previously proved.** The least orders for $b_2$ and $s_{\mathrm{TM}}$
  are five and four, respectively, and the least orders for $a_2$,
  $a_3$, and $a_4$ are six, eight, and eleven.
  [Dual indicator](ding-2026-dual-indicator-mahler-order-modulus-two.md) · [Thue–Morse](ding-2026-thue-morse-mahler-order.md) · [Modulus two](ding-2026-original-indicator-mahler-order-modulus-two.md) · [Modulus three](ding-2026-original-indicator-mahler-order-modulus-three.md) · [Modulus four](ding-2026-original-indicator-mahler-order-modulus-four.md)
- **Open.** The minimal-equation clause for $a_m$ remains for $m\ge 6$.
  The transcendence over $\mathbb Q(x)$ of the series for $a_m$, $b_2$,
  and $s_{\mathrm{TM}}$, and their algebraic independence relative to
  the Stern generating function, remain unresolved in this assessment.
  [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## ASSUMED-UNVERIFIED

Completeness of the literature search and publication priority for the
modulus-five order result remain unverified. The remaining minimal-equation,
transcendence, and algebraic-independence claims are outside this settlement.
