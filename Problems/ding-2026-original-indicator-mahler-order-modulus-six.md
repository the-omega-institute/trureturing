---
slug: ding-2026-original-indicator-mahler-order-modulus-six
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four
---

# The least homogeneous 2-Mahler order of Ding’s original modulus-six series

## Problem

Question 5 asks to “Determine the minimal 2-Mahler functional equations
satisfied by the generating functions” of the indicator families.
For the original sequence at modulus six, the seeds are $a_6(0)=0$
and $a_6(1)=1$. For every $n\ge1$,
$a_6(2n)=a_6(n)$ and
$a_6(2n+1)=a_6(n)+a_6(n+\mathbf{1}_{6\nmid a_6(n)})$.
Let $A(x)=\sum_{n\ge0}a_6(n)x^n$.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) ·
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) ·
[Preregistration #44765](https://github.com/the-omega-institute/trureturing/issues/44765)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Initial values and the recurrence at positive parent indices | `aSix` uses the indicator of nondivisibility by six with separate initial terms. |
| Ordinary generating series | `aSixSeries` casts the natural coefficients to $\mathbb Q$. |
| Minimal homogeneous equation | For each $k\in\mathbb N$, `HasHomogeneousMahlerOrder` asks for $p_0,\dots,p_k\in\mathbb Q[x]$, with $p_k\ne0$, such that $\sum_{i=0}^k p_i(x)A(x^{2^i})=0$ in $\mathbb Q[[x]]$. |
| Rational-function convention | `HasRationalMahlerOrder` uses arbitrary $p_i\in\mathbb Q(x)$ with the identity in $\mathbb Q((x))$ via expansion at zero. |
| Attainment | `aSixOperator` gives the 22 observation cofactors. `ding_q5_a_six` gives the least order for both conventions, the nonzero last coefficient, and the whole-series identity. |

## Motivation

Theorem 7 of Ding computes the rational 2-kernel rank of the original family.
The scalar Mahler order uses the polynomial relations between its digit series.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7)

## Gap

The 2-kernel rank measures the span of subsequences under binary extraction.
Scalar Mahler order measures dependence among the dilations of a single
generating series over a coefficient field. To turn the digit model into a
sharp order bound, one needs the full polynomial relation space of the
coordinate series at the common dilation. Only then can the independence
test account for every relation that could mask a relation among the scalar
observations.

## Route

The digit vector starts with one seed coordinate. The eleven active blocks
store both consecutive values, classified by the residues modulo six up to
simultaneous negation. The frozen coordinate stores the divisible first value.
The natural digit matrices $M_0,M_1$ give the transition
$T(x)=M_0+xM_1$ for the coordinate series $W$.

The first- and second-coordinate selectors satisfy an adjacent shift relation.
Their rows form $H(x)=L-xR$, with $H(x)W(x)=0$ and
$H(x)T(x)=\Pi H(x^2)$, where $\Pi$ interchanges the two gcd-three parity
classes. The degree-one coefficient test has 45 independent rows. Augmenting
with the three unit rows at the right selector pivots gives determinant 96
modulo 101. The coefficient tests therefore characterize all degree-one
relations as constant combinations of the selector rows.

For degree $D\ge2$, multiply by $T$ and take the two parity sections.
Each section has degree at most $\lfloor(D+1)/2\rfloor<D$.
Recombining and cancelling $T$ gives the three generators of the full
polynomial relation module. Taking sections modulo any $d\ge1$ gives the
corresponding result for $W(x^d)$.
[Chyzak, Dreyfus, Dumas and Mezzarobba, §4](https://arxiv.org/abs/1612.05518v2)

At common dilation $2^{20}$ the three selectors and 21 observation rows
give a square matrix. Its determinant at $x=2$ modulo 101 is 58, so no
nontrivial linear combination of the first 21 shifted copies of $A$
can vanish. The level-21 signed maximal minors give the attaining
operator with last coefficient 28 at the same evaluation. Multiplying
a rational-function equation by a common denominator preserves the last
nonzero coefficient and yields the corresponding power-series identity.

## Falsifier

Any homogeneous equation with a nonzero last coefficient and order at most
20 would refute the lower bound. A nonzero coefficient of the series
obtained by applying the named operator would refute the proposed attaining
equation.

## Evidence

The scoped Lean proofs use the augmented coefficient determinant 96 modulo
101 and the evaluations 58 and 28 at $x=2$ modulo 101. The first certifies
degree-one relation generation. The second excludes every order through
20, and the third certifies nonvanishing of the symbolic last minor.
The attaining equation uses the public AFour signed-minor annihilation
identity. Its integration evidence requires that interface on the selected
base. The source-level checks cover the original modulus-six series in
both coefficient conventions.

## Triage

The minimum homogeneous order for the original modulus-six series is 21.
The other clauses of Question 5, including the algebraic relations with the
Stern generating function, are separate questions.
[Digit model](../D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.lean) ·
[Relation module](../D5/S1/Recurrence/DingDualIndicator/ASixRelations.lean) ·
[Order proof](../D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.lean)

## ASSUMED-UNVERIFIED

Completeness of the literature search and publication priority are unverified.
