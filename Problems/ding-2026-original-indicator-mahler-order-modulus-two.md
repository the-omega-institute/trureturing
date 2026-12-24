---
slug: ding-2026-original-indicator-mahler-order-modulus-two
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-two series

## Problem

Section 13, Question 5 of Yubo Ding’s *Reduction and Complexity of
Meta-Automatic and Meta-Regular Sequences* asks for minimal 2-Mahler
functional equations for the generating functions of $a_m$, $b_2$, and
$s_{\mathrm{TM}}$, their transcendence over $\mathbb Q(x)$, and their
algebraic independence relative to the Stern generating function. This
dossier settles the minimal-equation clause for $a_m$ at $m=2$.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Preregistration #44630](https://github.com/the-omega-institute/trureturing/issues/44630)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| $a_2(0)=0$, $a_2(1)=1$, and $a_2(2n)=a_2(n)$ | The initial and even equations of `aTwo`. |
| $a_2(2n+1)=a_2(n)+a_2(n+\mathbf 1_{2\nmid a_2(n)})$ for $n\ge1$ | In `aTwo`, the indicator is `aTwo n % 2`. |
| $A(x)=\sum_{n\ge0}a_2(n)x^n$ | `aTwoSeries` casts each coefficient to $\mathbb Q$. |
| An order-$k$ homogeneous equation | The shared `HasHomogeneousMahlerOrder` requires polynomials $p_0,\ldots,p_k$ over $\mathbb Q$, $p_k\ne0$, and $\sum_{i=0}^k p_i(x)A(x^{2^i})=0$ in $\mathbb Q[[x]]$. |
| A realizing operator and the least order | `aTwoOperator` supplies the seven signed minors. `ding_q5_a_two` gives `IsLeast (homogeneousMahlerOrders aTwoSeries) 6`. |

[Recurrence (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1)

## Motivation

Theorem 7 gives the original indicator sequence at modulus two a
six-dimensional rational 2-kernel and an explicit digit representation.
The proof uses six digit coordinates to construct an order-six operator
with nonzero last coefficient. The lower bound uses polynomial linear
independence of the first six dilations of the generating series.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7) · [Equation (10.6)](https://arxiv.org/html/2612.17056v2#S10.E6)

## Gap

The rational-function convention interprets the equation in
$\mathbb Q((x))$ at $x=0$. Multiplication by a common nonzero polynomial
denominator preserves the last nonzero coefficient, so it gives a
polynomial equation of the same order. Conversely a polynomial
equation in $\mathbb Q[[x]]$ holds under the Laurent-series embedding.
The Lean statement uses the polynomial convention.

## Route

The initial coordinate at $n=0$ loops under digit zero and enters the
odd–odd pair $(1,1)$ under digit one. For positive indices, the digit
coordinates store the even first entry or the consecutive pair in the
odd–even or odd–odd case. In order $(Z,F,B,C,D,E)$ the vector of
generating series satisfies $W(x)=T(x)W(x^2)$, where

$$
T(x)=\begin{pmatrix}
1&0&0&0&0&0\\
0&1+2x&0&0&x&x\\
0&0&x&x&1&0\\
0&0&0&x&1&1\\
x&0&1&0&0&0\\
x&0&1&1&0&0
\end{pmatrix}.
$$

The output is $A=F+B+D$, with row $o=(0,1,1,0,1,0)$.
The determinant of $T$ is $1+2x$. Multiplying a polynomial relation
row by $T$ and taking even and odd coefficient sections gives relation
rows with degree bound $\lfloor(D+1)/2\rfloor$. The sections recover
the multiplied row, and multiplication by $T$ is injective. This
reduces independence to degree at most one. The coefficient test
uses coefficients at indices $0,1,2,3,4,5,7,8,9,10,11,14$ of the six
coordinate series and their shifts by $x$. Its determinant is $512$.
For the section operation, see Chyzak, Dreyfus, Dumas and Mezzarobba,
§4, Lemma 4.1.
[*Computing solutions of linear Mahler equations*](https://arxiv.org/abs/1612.05518v2)

At level $s$ the observation matrix $R_s$ has row
$oT(x^{2^i})\cdots T(x^{2^{s-1}})$ for $0\le i\le s$, with empty
product for $i=s$. The sections modulo $32$ retain independence at
$W(x^{32})$. Since $\det R_5(1)=2$, the first six dilations of $A$ are
polynomially independent. At level six, $p_i=(-1)^i\det R_{6,\widehat i}$,
where $R_{6,\widehat i}$ deletes row $i$. Cofactor expansion gives the
whole-series relation. The last coefficient is
$\det R_5(x)\det T(x^{32})$ and evaluates to $6$ at $x=1$.

## Falsifier

A nonzero polynomial relation among $A(x),A(x^2),\ldots,A(x^{32})$
would refute the lower bound. A nonzero coefficient of the series
obtained by applying the signed-minor operator to $A$ would refute
that witness.

## Evidence

The Lean theorem `D5.S1.Recurrence.DingDualIndicator.ATwo.ding_q5_a_two`
exhibits order six and excludes every smaller order.
[Lean](../D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.md)

## Triage

The proof treats the minimal equation at $m=2$ for the original $a_m$
family. The other moduli, the $s_{\mathrm{TM}}$ equation, and the
transcendence and algebraic independence clauses are outside this result.

## ASSUMED-UNVERIFIED

Completeness of the literature search, subsequent results, and
publication priority are unverified.
