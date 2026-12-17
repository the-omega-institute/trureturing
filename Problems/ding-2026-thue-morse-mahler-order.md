---
slug: ding-2026-thue-morse-mahler-order
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two
---

# The minimal homogeneous 2-Mahler equation for Ding’s Thue–Morse series

## Problem

Section 13, Question 5 of Yubo Ding’s *Reduction and Complexity of
Meta-Automatic and Meta-Regular Sequences* asks for the minimal
2-Mahler equations of three generating series. For the
Thue–Morse-coupled Stern sequence $s=s_{\mathrm{TM}}$, Section 11,
equation (11.3) gives $s(0)=0$, $s(1)=1$, and, for $n\ge 1$,
$$
s(2n)=s(n),\qquad s(2n+1)=s(n)+2s(n+(s(n)\bmod 2))+1 .
$$
This dossier settles the least homogeneous order for its series $F$.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Recurrence](https://arxiv.org/html/2612.17056v2#S11.E3) · [#44628](https://github.com/the-omega-institute/trureturing/issues/44628)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| The two initial values and the even and odd recurrences | The natural-valued sequence `stern` and its digit equations. |
| $F(x)=\sum_{n\ge0}s(n)x^n$ | `thueMorseSeries` has the rational cast of `stern n` as coefficient $n$. |
| Homogeneous order $k$ | `HasHomogeneousMahlerOrder F k` requires a zero sum of $p_i(x)F(x^{2^i})$ for $0\le i\le k$, with rational polynomials $p_i$ and $p_k\ne0$. |
| An attaining operator and the least order | `thueMorseOperator` gives the five coefficients. `ding_q5_thue_morse` proves `IsLeast (homogeneousMahlerOrders thueMorseSeries) 4`. |

## Motivation

The five digit coordinates in Proposition 13 of Section 11.3 give a
first-order matrix equation. Minimality of a scalar equation depends on polynomial
relations among those coordinates and among the scalar dilations
expressed in them. The homogeneous polynomial convention is shared
with the modulus-two dual indicator result.
[Digit matrices](https://arxiv.org/html/2612.17056v2#S11.E10) · [Modulus-two dossier](ding-2026-dual-indicator-mahler-order-modulus-two.md)

## Gap

A rational-function equation is interpreted in $\mathbb Q((x))$.
Clearing a common nonzero polynomial denominator gives an equation
in $\mathbb Q[[x]]$ and preserves the highest nonzero coefficient.
Every polynomial equation also holds in $\mathbb Q((x))$.

## Route

The parity of $s(n)$ is the parity of the binary digit sum of $n$.
For each parity, affine coefficients in $(s(n),s(n+1),1)$ verify the
digit transitions for
$Z(n)=(s(n),s(2n+1),s(4n+1),s(4n+3),s(8n+5))^\mathsf{T}$.
The vector series $V$ of these coordinates satisfies $V(x)=T(x)V(x^2)$,
where $T=A_0+xA_1$ and $\det T(1)=16$.

The row $r(x)=(4-3x,-3x,5x,-4x,x)$ satisfies $r(x)T(x)=r(x^2)$.
The constant term of $rV$ vanishes, so $rV=0$ by comparing
coefficients in $r(x)V(x)=r(x^2)V(x^2)$. For degree at most one,
the first nine columns of the nine-by-ten coefficient test have
determinant $75396096$. Subtracting the appropriate constant multiple
of $r$ cancels the tenth coefficient, leaving the nonsingular test.

For degree bound $D\ge2$, the two coefficient sections of a relation
multiplied by $T$ have bound $\lfloor(D+1)/2\rfloor$. Induction shows
that the two sections are polynomial multiples of $r$. Their
recombination is therefore a polynomial multiple of $r(x^2)$.
Injectivity of multiplication by $T$ gives the polynomial span of
$r(x)$. Taking sections modulo $2^k$ gives the corresponding result
for $V(x^{2^k})$.
[Cartier sections in linear Mahler equations, §4](https://arxiv.org/abs/1612.05518v2)

At a common level $k$, the row for $F(x^{2^i})$ is
$e_1 T(x^{2^i})\cdots T(x^{2^{k-1}})$, with empty product for $i=k$.
Appending $r(x^{2^k})$ gives the matrix $B_k$. The determinant
of $B_3$ evaluates to $16$ at $x=1$. A relation among the four dilations
would make the corresponding combination of observation rows a
polynomial multiple of $r(x^8)$. The nonzero determinant forces every
coefficient of that combination to vanish. Thus $F(x),F(x^2),F(x^4),F(x^8)$
are linearly independent over $\mathbb Q[x]$ in $\mathbb Q[[x]]$.
The five signed minors obtained by deleting the respective observation
rows of $B_4$ give the attaining operator. Its leading coefficient
evaluates to $256$ at $x=1$.

## Falsifier

A nonzero polynomial relation among $F(x),F(x^2),F(x^4),F(x^8)$
would refute minimality. A nonzero coefficient of the series sum
using the five signed minors would refute the proposed order-four
equation.

## Evidence

`ding_q5_thue_morse` gives the least order in Lean. Its attainment
proof uses `thueMorseOperator`, and its lower bound uses the independence
of the first four dilations.
[Lean proof](../D5/S1/Recurrence/DingThueMorse/MahlerOrder.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/DingThueMorse/MahlerOrder.md)

## Triage

The homogeneous 2-Mahler order of the generating series of $s_{\mathrm{TM}}$ is four.
The other series and the transcendence and independence clauses of
Question 5 lie outside this dossier.

## ASSUMED-UNVERIFIED

Exhaustiveness of the literature search and publication priority
remain unverified.
