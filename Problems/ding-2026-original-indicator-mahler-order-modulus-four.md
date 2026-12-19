---
slug: ding-2026-original-indicator-mahler-order-modulus-four
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-four series

## Problem

The modulus-four clause of Question 5 asks for a minimal 2-Mahler
equation for the ordinary generating series of the original indicator
sequence. Write $A(x)=\sum_{n\ge0}a_4(n)x^n$. The recurrence starts with
$a_4(0)=0$ and $a_4(1)=1$. It gives $a_4(2n)=a_4(n)$ and
$a_4(2n+1)=a_4(n)+a_4(n+\mathbf 1_{4\nmid a_4(n)})$ for $n\ge1$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) · [Preregistration #44696](https://github.com/the-omega-institute/trureturing/issues/44696)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| The initial values and both branches of the original recurrence | The defining equations of `aFour` use the indicator of nondivisibility by four. |
| The ordinary generating series | `aFourSeries` casts the natural coefficients to $\mathbb Q$. |
| A homogeneous order-$k$ equation | For $k\in\mathbb N$, `HasHomogeneousMahlerOrder` requires polynomials $p_0,\ldots,p_k\in\mathbb Q[x]$ with $p_k\ne0$ and $\sum_{i=0}^k p_i(x)A(x^{2^i})=0$ in $\mathbb Q[[x]]$. |
| An attaining operator and exclusion of every smaller order | `aFourOperator` supplies the signed minors. `ding_q5_a_four` states least order eleven and certifies that this operator satisfies the whole-series identity and has nonzero last coefficient. |

## Motivation

Theorem 7 gives rational 2-kernel rank twelve and a digit representation
with the initial coordinate, five active pairs, and the divisible
coordinate. The exact scalar order uses the polynomial relations
among their generating series.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7)

## Gap

For the rational-function convention, interpret dilation equations in
$\mathbb Q((x))$ at zero. Clearing denominators preserves the order
and yields a polynomial equation. Conversely, polynomial equations
embed into the Laurent series ring. The Lean statement uses
polynomial coefficients and the formal power series ring.

## Route

For active pairs $(u,v)$ the digit transitions take $(u,u+v)$ and
$(u+v,v)$. If the new first entry is divisible by four, the state
only needs this entry. Both of its child first entries, $u$ and $2u$,
remain divisible by four. This gives the two source-checked digit
matrices and the system $V(x)=M(x)V(x^2)$.

In zero-based coordinates the digit rows give $V_9=xV_6$. Indeed,
$V_9-xV_6$ is invariant under substitution of $x^2$ and has zero
constant coefficient. Let $P$ delete coordinate nine and $L(x)$
insert $x$ times coordinate six. Then $U=PV$, $V=L(x)U$ and
$U(x)=B(x)U(x^2)$ for $B(x)=PM(x)L(x^2)$. The entries of $B$ have
degree at most three and $\det B(0)=1$.

The coefficient test has columns indexed by the eleven retained
coordinates and their shifts of degrees zero through three. Its
44 rows use indices $0$ through $24$, $26$ through $36$, $38$ through
$41$, $44$ through $46$, and $52$. Its determinant is $84$ modulo
$101$. Multiplying by $B$ and taking the even and odd sections of
a relation lowers the degree bound $D>3$ to $\lfloor(D+3)/2\rfloor$.
Since $B$ has nonzero determinant, the coefficient test thus rules
out every nonzero polynomial row relation on $U$. The adjugate identity
gives the needed injectivity of right multiplication by $B$ on
$\mathbb Q[x]^{11}$.
[Chyzak, Dreyfus, Dumas and Mezzarobba, §4, Lemma 4.1](https://arxiv.org/abs/1612.05518v2)

At common dilation $2^s$, each observation row is the dilated output
row multiplied by the transitions up to that level. Sections modulo
$2^{10}$ transfer independence to $U(x^{2^{10}})$. The level-ten
observation determinant is $83$ at $x=2$ modulo $101$. At level
eleven, the signed maximal minors give an operator. Its last
coefficient specializes to $-83\cdot62=5$ modulo $101$.

## Falsifier

A nonzero polynomial relation among the first eleven dilations
would refute the lower bound. A nonzero coefficient of the series
obtained by applying the signed-minor operator would refute the
proposed witness.

## Evidence

Lean checks both digit transitions and the scalar readout at every
natural index. The order proof checks the coordinate identity, the
modular determinant computations and the adjugate identities. The
attaining equation holds coefficientwise in $\mathbb Q[[x]]$.
[Digit model](../D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.lean) · [Order proof](../D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.md)

## Triage

The twelve digit series satisfy $V_9=xV_6$ with zero-based indices.
Removing coordinate nine gives eleven polynomially independent
coordinates. At common dilation the level-ten observation determinant
excludes orders through ten, and the level-eleven signed minors give
an equation with nonzero coefficient at index eleven. The least
homogeneous 2-Mahler order of $A$ is exactly $11$, attained by
`aFourOperator` in
`D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four`.

This settles the $a_4$ minimal-equation clause of Question 5. The
transcendence of $A$ over $\mathbb Q(x)$ and its algebraic independence
relative to the Stern generating function remain open in this
formalization. The minimal equations for other series are separate
clauses.

## ASSUMED-UNVERIFIED

Completeness of the literature search and publication priority are
unverified.
