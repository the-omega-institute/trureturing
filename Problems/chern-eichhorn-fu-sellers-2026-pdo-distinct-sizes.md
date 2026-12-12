---
slug: chern-eichhorn-fu-sellers-2026-pdo-distinct-sizes
bibkey: cherneichhornfusellers2026pdobijection
doi: null
url: https://arxiv.org/abs/2611.39282v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/DesignatedSummands
---

# Chern–Eichhorn–Fu–Sellers distinct-size bijection

## Problem

The first question of §6, printed p. 20, in Shane Chern, Dennis Eichhorn,
Shishuo Fu and James A. Sellers, *Convolutive sequences, III: A bijective
approach to the 2-convolutivity of the PDO function and beyond*,
arXiv:2611.39282v1, reads as follows.

> First, let div(λ) denote the number of different part sizes in a partition λ with designated summands. It was shown in [7, Theorem 1.3] that
>
> $$U_2\left(\sum_{\lambda\in\mathrm{PDO}}x^{\operatorname{div}(\lambda)}q^{|\lambda|}\right)=\left(\sum_{\lambda\in\mathrm{PDO}}x^{\operatorname{div}(\lambda)}q^{|\lambda|}\right)^2.\tag{6.1}$$
>
> The parametrization (1.4) is equivalent to this 2-convolutive relation through the substitution of variables
>
> $$X\mapsto-\frac{2-x+\sqrt{x^2-4x}}{2}.$$
>
> However, since this substitution is not linear, there is no direct way to translate the bijection related to the set $\mathcal{D}_{1,\pm0}\times\mathcal{D}_{2,\pm1}$, as stated in Theorem 5.1, into the setting of the PDO set. In other words, a bijective proof of (6.1) remains open.

The operator $U_2$ takes the coefficient of $q^{2n}$ to that of $q^n$.
For every pair of natural numbers $n,k$, give an explicit equivalence between
partitions of weight $2n$ into positive odd parts with one designated copy
at each occupied size and exactly $k$ occupied sizes, and ordered pairs of
such marked odd partitions of total weight $n$ with aggregate count $k$.
A size present in both components contributes once per component. Empty
components and $n=k=0$ are included. [Primary source](https://arxiv.org/pdf/2611.39282v1#page=20) · [Library note](../Library/Algebra/cherneichhornfusellers2026pdobijection.md)

## Motivation

The frozen designated-summand counting module records the index of the marked
copy at each positive multiplicity and uses ordered tuples. Equation (6.1)
asks for an additional compatibility, the preservation of the sum of the
distinct-size counts under weight halving. [Designated summands](../D5/S3/Combinatorics/Partitions/DesignatedSummands.lean)

## Gap

Fu and Sellers prove the bivariate equality in [7, Theorem 1.3]. Theorem 1.1
of the source gives a bijection for unrefined PDO 2-convolutivity. Its
Theorem 5.1 preserves a signed charge on the four distinct-part rows. The
charge counts a difference of row lengths, whereas (6.1) counts occupied
sizes of marked odd partitions. The signed encoding and finite cancellation
connect those two statistics. [References and §6](https://arxiv.org/pdf/2611.39282v1#page=20)

## Route

Encode each mark by its two numbers of neighbouring copies. Give each
occupied size one of four labels of charges +1, −1, 0 and 0. A local
equivalence turns the decorated mark into two ordinary multiplicities and
two bits. Apply Glaisher's binary expansion to the ordinary columns and the
charge-preserving halving of Theorem 5.1 to the resulting four rows. At
charge $k$, count $k$ forces the all-positive label word. For counts
above $k$, use the equivalences already constructed at those counts to
match underlying objects and copy their ordered label words. Alternating
paths between this matching and the full decorated matching give the new
equivalence at count $k$. Traverse the path in reverse for the inverse.

## Falsifier

A coefficient mismatch at any $n,k$ would rule out the stated bijection.
For the construction, a failure of either inverse law, of the weight equation,
or of the summed distinct-size equation on a legal input would refute the
claimed map. The source and target include all choices of each designated
copy.

## Evidence

The theorem `ChernEichhornFuSellers.result` is witnessed by the explicit
equivalence `exactEquiv n k`, which packages both
directions on the literal weight-and-count subtypes. The exported equations
give both inverse laws, both weight equations and both count equations for
`halve` and `double`. The origin maps the empty partition to the pair of
empty partitions. For positive $k$, both fibres are inhabited exactly when
$k^2\le 2n$. The sum of the first $r$ odd sizes is $r^2$, and balanced
counts realize the minimum on the pair side, with surplus weight placed at
size one. [Lean endpoint](../D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.lean)

## Triage

theorem. The first question in §6 asks for the weight- and count-preserving
bijection. The construction settles this question of [issue #42773](https://github.com/the-omega-institute/trureturing/issues/42773).

## ASSUMED-UNVERIFIED

Coverage of later and unindexed literature remains unverified. The Lean
construction uses finite choice in its infrastructure, so the publication
claim is the mathematical bijection and inverse, with executability of the
public Lean definitions outside this claim.
