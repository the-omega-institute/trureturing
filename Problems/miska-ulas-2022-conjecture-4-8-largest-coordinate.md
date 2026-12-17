---
slug: miska-ulas-2022-conjecture-4-8-largest-coordinate
bibkey: miskaulas2022sigma
doi: 10.1142/S1793042124500635
url: https://arxiv.org/abs/2203.03942v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/MiskaUlasSigmaThreeBound.result
---

# The largest-coordinate bound of Miska–Ulas Conjecture 4.8

## Problem

For each integer $n\ge4$, let $X_n=(x_1,\ldots,x_n)$ be a nondecreasing tuple of positive integers and let $m\in\mathbb N$ satisfy $m=\sigma_3(X_n)=\sigma_n(X_n)$. The second inequality in Conjecture 4.8 asserts

$$
x_n\le \frac{27n^4-190n^3+471n^2-500n+216}{12}.
$$

Here $\sigma_j$ is the elementary symmetric sum over $j$ distinct indices. The corresponding Lean tuple has type `Fin n → ℕ` and its last index has value `n - 1`. Both equalities involving `m` and the positivity and order conditions appear in the Lean statement. The bound is evaluated over the rationals. [Version 1, p. 16](https://arxiv.org/pdf/2203.03942v1#page=16) · [#42268](https://github.com/the-omega-institute/trureturing/issues/42268)

## Motivation

The family used in the degree-six product refutation attains the quartic. The universal upper bound concerns every solution of the symmetric equation at each order $n\ge4$. [Conjunction dossier](miska-ulas-2022-sigma-three-conjecture-4-8.md)

## Gap

The product refutation supplies an attaining family for the quartic. A universal coordinate bound must cover all positive nondecreasing solutions, including tuples outside that family.

## Route

For $n\ge34$, isolate the final two entries $c\le d$ and write $A=\prod Z-\sigma_1(Z)$, $B=\sigma_2(Z)$ and $C=\sigma_3(Z)$ for the prefix $Z$. The equation gives $Acd=B(c+d)+C$ and the integer gap $Ac-B\ge1$. Shifted symmetric sums control the case $A\le(n-2)^2$. The maximum prefix entry controls the relative gap when $A>(n-2)^2$. For $4\le n\le33$, a finite certificate prunes nondecreasing prefixes using the coordinatewise monotonicity of $\sigma_3/\sigma_n$ and checks exact divisibility at the last two entries. The Scribe theorem refers to `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le`.

## Falsifier

A nondecreasing positive integer tuple of order at least four with $\sigma_3=\sigma_n$ and last entry greater than the printed quartic would contradict the bound.

## Evidence

- The Lean endpoint is `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le`. Its large-order proof calls `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargeOrder.last_coordinate_le`, and its finite-order proof uses the kernel-checked prefix search and soundness theorem in the endpoint module.
- The canonical Scribe source binds the endpoint to this dossier as a proof of the coordinate clause. The frozen conjunction refutation has its own dossier and resolution claim. [Conjunction dossier](miska-ulas-2022-sigma-three-conjecture-4-8.md)
- The paper's definitions and the statement are in arXiv version 1, pp. 1–2 and 16. OpenAlex associates the journal article and the preprint with one record and lists arXiv:2601.14057v1 as a citing work. Its citation concerns the second elementary symmetric sum and gives no equivalent coordinate theorem. [Version 1](https://arxiv.org/pdf/2203.03942v1#page=16) · [OpenAlex](https://openalex.org/W4392842888) · [Citing paper](https://arxiv.org/html/2601.14057v1) · [#42268](https://github.com/the-omega-institute/trureturing/issues/42268)

## Triage

Theorem. The result proves the last-coordinate inequality for all orders in version 1. The printed conjunction is false through the degree-six product inequality.

## ASSUMED-UNVERIFIED

Journal wording and revisions are unverified because the publisher returned HTTP 403 for the full text. The version record shows arXiv v1, and the repository, title and identifier searches and the OpenAlex citation screen found no equivalent resolution of the coordinate clause. Coverage beyond those sources and publication priority are `ASSUMED-UNVERIFIED`.
