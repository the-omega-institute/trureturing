---
slug: mehdi-nezhad-2026-mixed-weight-independent-domination
bibkey: mehdinezhad2026comaximaldomination
doi: 10.48550/arXiv.2611.08022
url: https://arxiv.org/abs/2611.08022v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DUFStructure.Intersecting
---

# Mehdi-Nezhad’s Problem 7.2 on mixed-weight independent domination

## Problem

Elham Mehdi-Nezhad, *Domination and maximal intersecting families in
comaximal graphs of commutative rings*, arXiv:2611.08022v1 (2026).

> Determine $i(\mathfrak T_k[w])$ for $w(A)=c\prod_{j\in A}t_j$ with
> $c,t_1,\dots,t_k>0$, when some $t_j$ are smaller and some larger than
> $1$. The cases where all $t_j\le1$ or all $t_j\ge1$ are covered by
> Theorem 4.4 (with $c\prod_jt_j$ in place of $c$ and $a_j=1/t_j$) and
> by Proposition 6.5.

Definition 2.2 fixes $k\ge2$, the ground set $U=[k]=\{1,\dots,k\}$ and
the type family $\mathcal P_k$ of nonempty proper subsets of $U$. The
graph $\mathfrak T_k$ joins disjoint types. For positive cardinal
weights, a blow-up replaces each type by an independent fibre of the
specified cardinality and joins all vertices across adjacent fibres.
For arbitrary positive real weights, Section 4 interprets
$i(\mathfrak T_k[w])$ as the minimum of $\sum_{A\in\mathcal F}w(A)$
over the inclusion-maximal intersecting subfamilies of $\mathcal P_k$.
The two strict inequalities are existence conditions on coordinates.
Other factors may equal $1$.
[Problem 7.2](https://arxiv.org/html/2611.08022v1#S7.Thmtheorem2)

## Motivation

Theorem 4.1 identifies the independent dominating sets of a cardinal
blow-up with unions of fibres indexed by maximal intersecting families.
Lemma 4.2 characterizes those families by intersection and the choice
of exactly one type from each complementary pair. Corollary 4.3 then
bounds the minimum below by the sum of the cheaper type in each pair
and above by a star. The repository already represents intersection of
finite set families through the predicate used in the motivation GID.
[Section 4](https://arxiv.org/html/2611.08022v1#S4)

## Gap

In Theorem 4.4 the paper uses nonnegative logarithms of the reciprocal
factors and a small strictly increasing additive perturbation to break
ties. When all $t_j\le1$, this gives the complementary-pair lower bound
with $a_j=1/t_j$ and the prefactor $c\prod_j t_j$. In Proposition 6.5
the paper assumes all $t_j\ge1$, adjoins the full set, and normalizes to
product biases $p_j=t_j/(1+t_j)$. Complementation transfers the problem
to biases $1-p_j\le1/2$. Monotonicity and the uniform-bias intersection
bound of Theorem 6.4 give the optimum, attained by the star through a
coordinate $m$ of least factor, with weight
$c(t_m\prod_{j\ne m}(1+t_j)-\prod_jt_j)$. Theorem 6.4 cites Fishburn,
Frankl, Freed, Lagarias and Odlyzko and Friedgut. The mixed regime
requires a bound that retains the subunit factors while accounting for
the others.
[Theorem 4.4](https://arxiv.org/html/2611.08022v1#S4.Thmtheorem4)
· [Proposition 6.5](https://arxiv.org/html/2611.08022v1#S6.Thmtheorem5)

## Route

Write $t_A=\prod_{j\in A}t_j$, with $t_\varnothing=1$, and let
$L=\{j\in U:t_j<1\}$ and $H=U\setminus L$. The candidate minimum is

$$
\frac c2\left(\prod_{j\in H}(1+t_j)\right)
\sum_{B\subseteq L}\min\{t_B,t_{L\setminus B}\}-ct_U.
$$

For each $\ell\in L$, the proposed attaining family consists of the
proper types $A$ for which $B=A\cap L$ has $t_B<t_{L\setminus B}$, or
has equal products and contains $\ell$.

Adjoin $U$ to a maximal intersecting family. The choice of one member
from every complementary pair and intersection make the extended
family increasing. Normalize cube weights by $\prod_{j\in U}(1+t_j)$.
Set the factors in $H$ to one, and compare the resulting distribution
with the original one by FKG. The base product weight satisfies
equality in the log-supermodularity condition. The family indicator
and the product tilt restoring the $H$ factors are increasing.
Consequently, the normalized weight at the base gives a lower bound.
Sum the cheaper member of each complementary pair at the base and
project to $L$. The number of extensions across $H$ cancels in the
normalization. Restore the scale and subtract the weight $ct_U$.

Strict inclusion within $L$ decreases the selected product and
increases its complementary product. The threshold therefore defines
an increasing family that selects a cheaper member of every pair, with
the given tie rule. Its extension to the full cube depends only on
$A\cap L$, so summing over $H$ contributes $\prod_{j\in H}(1+t_j)$.
Restriction to proper types gives a maximal intersecting family.

## Falsifier

A mixed positive vector admitting a maximal intersecting family with
weight below the displayed expression would refute the lower bound.
A low tie coordinate whose threshold family fails maximality or whose
weight differs from the expression would refute the attainment clause.

## Evidence

The Lean target uses $\operatorname{Fin} k$ with labels shifted by one
and reuses the existing finite-family intersection predicate. It
quantifies over every natural $k$, every real $c\ge0$, and every positive
factor vector with a coordinate strictly below $1$. That coordinate
implies $k>0$, which suffices to extend a maximal family to the cube
by adjoining the full set. Multiplication by $c\ge0$ preserves the
lower bound. The conclusion asserts that the collection of maximal
families is nonempty, the finite minimum equals the expression, and every
$\ell\in L$ gives a maximal family of that weight. The existence of a
maximal family is supplied by the attaining construction.
[Lean source](../D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.lean)
· [Paper citation](../Library/Algebra/mehdinezhad2026comaximaldomination.md)

## Triage

Problem 7.2 asks for the positive-real objective of Section 4 on
$k\ge2$ with a factor below $1$ and a factor above $1$. On those inputs,
$c>0$ implies $c\ge0$ and the low factor supplies the required witness.
Thus the general result gives the minimum asked for in the mixed case
and an attaining family for every low tie coordinate. It also applies
when all factors are at most $1$ and at least one is below $1$, and
when $c=0$ in its stated factor domain. For $k=1$ and $0<t_1<1$,
the empty family is the only maximal family of proper types, and
the formula gives $ct_1-ct_1=0$.

## ASSUMED-UNVERIFIED

The literature screen is partial. The full scope of the related biased
intersection and voting results identified in the search remains
unverified. [Search scope and criteria](https://github.com/the-omega-institute/trureturing/issues/27974)
