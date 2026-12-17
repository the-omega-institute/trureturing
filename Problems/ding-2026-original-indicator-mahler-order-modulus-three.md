---
slug: ding-2026-original-indicator-mahler-order-modulus-three
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-three series

## Problem

For $n\ge1$, Ding’s equation (10.1) at modulus three defines
$a_3(2n)=a_3(n)$ and
$a_3(2n+1)=a_3(n)+a_3(n+\mathbf 1_{3\nmid a_3(n)})$, with
$a_3(0)=0$ and $a_3(1)=1$. The modulus-three minimal-equation clause of
Question 5 asks for the least $k$ and an attaining homogeneous equation
for $A_3(x)=\sum_{n\ge0}a_3(n)x^n$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) ·
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) ·
[#44687](https://github.com/the-omega-institute/trureturing/issues/44687)

## Motivation

Ding’s Theorem 7 gives the original indicator sequence at modulus three
an eight-dimensional rational 2-kernel and a digit representation on
eight coordinates. The order-six proof for $a_2$ uses signed observation
minors for attainment and parity sections for the lower bound.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7) ·
[Modulus-two proof](ding-2026-original-indicator-mahler-order-modulus-two.md)

## Gap

The rational-function convention interprets the equation in
$\mathbb Q((x))$. Clearing a common nonzero polynomial denominator
preserves the highest nonzero coefficient and gives the same order in
$\mathbb Q[[x]]$. The Lean theorem uses rational polynomial coefficients
and formal power series.

## Route

The initial coordinate enters the pair $(1,1)$ on digit one. In an
active block the pair is stored according to its ratio modulo three,
and a divisible first coordinate is stored in the frozen coordinate.
The vector series $W$ satisfies $W(x)=T(x)W(x^2)$ with
$\det T(x)=(1+2x)(1+x+x^2)$. The coefficient test for degree at most
one uses indices $0,1,2,3,4,5,6,7,8,9,11,12,13,16,17,18$ and has
determinant $-118098$. Parity sections of a relation multiplied by
$T$ lower any degree bound $D\ge2$ to $\lfloor(D+1)/2\rfloor$.

At a common substitution level $s$, the observation matrix $H_s$
has row $cT(x^{2^i})\cdots T(x^{2^{s-1}})$ for $0\le i\le s$,
where $c$ is the output row. Sections modulo 128 preserve independence
at $W(x^{128})$. Since $\det H_7(1)=234$, the determinant is nonzero
in $\mathbb{Q}[x]$. All eight rows of $H_7(0)$ equal $c$, so the
determinant is a nonunit in $\mathbb{Q}[x]$. Right multiplication by
$H_7$ is injective on polynomial row vectors, and $H_7$ is invertible
over $\mathbb{Q}(x)$. This injectivity gives independence of the first
eight scalar dilations over $\mathbb{Q}[x]$. The signed row
minors of $H_8$ supply the equation, with
$p_8(x)=\det H_7(x)(1+2x^{128})(1+x^{128}+x^{256})$ and $p_8(1)=2106$.

The even digit permutes the active residue classes and acts by the
determinant-one Stern matrix on each active pair. The initial and
frozen coordinates are fixed by this digit. Thus the even digit gives
an invertible constant term and permits the same parity-section degree
descent wherever this representation is available. The finite
coefficient and observation determinants used here concern modulus
three.

## Falsifier

A nonzero polynomial relation among the first eight dilations would
refute minimality. A nonzero coefficient of the series sum using
the signed minors would refute the proposed equation.

## Evidence

The Lean theorem `D5.S1.Recurrence.DingDualIndicator.AThree.ding_q5_a_three`
attains order eight and excludes every smaller order.
[Lean](../D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.lean) ·
[Blueprint](../Blueprint/D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.md)

## Triage

### What the settlement shows

- **Proved at modulus three.**
  `D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.ding_q5_a_three`
  settles the minimal-equation clause for $a_3$ in Question 5. Parity
  sections reduce the lower bound for arbitrary polynomial coefficients
  to a degree-one determinant test on the eight coordinate series.
  The injective row action of $H_7$ over $\mathbb{Q}[x]$ then gives
  independence of the first eight dilations. The signed minors at level
  eight attain the bound, with nonzero last coefficient. Theorem 7 supplies
  the digit representation used in this argument.
  [Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7)
- **Previously proved for the neighboring series.** The least orders
  for $a_2$, $b_2$, and $s_{\mathrm{TM}}$ are six, five, and four,
  respectively, by
  `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two`,
  `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`, and
  `D5/S1/Recurrence/DingThueMorse/MahlerOrder.ding_q5_thue_morse`.
- **Open in this assessment.** The minimal-equation clause for $a_m$
  at $m\ge4$ still needs modulus-specific independence and attainment
  arguments or uniform replacements for them. The parity descent can
  be used with a degree-one transition and invertible constant term,
  while the determinants here certify the checks at $m=3$. The
  transcendence and algebraic independence relative to the Stern
  generating function requested in Question 5 are unresolved here.
  [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## ASSUMED-UNVERIFIED

Completeness of the literature search, subsequent results, and
publication priority are unverified.
