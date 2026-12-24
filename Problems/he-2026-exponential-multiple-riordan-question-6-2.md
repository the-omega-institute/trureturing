---
slug: he-2026-exponential-multiple-riordan-question-6-2
bibkey: he2026exponentialfiberproducts
doi: 10.48550/arXiv.2611.17748
url: https://arxiv.org/abs/2611.17748v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2
---

# Finite-order exponential multiple Riordan arrays

## Problem

Question 6.2 reads “Classify the conjugacy classes of elements of finite
order in EMRℓ over C, and relate them to those in the generalized
Riordan groups R⁽ʳ⁾. Which finite groups embed in EMRℓ?”
He then relates the question to the ordinary Riordan group and its
split extensions by Appell groups. The paper takes $\ell\ge 2$.
[Question 6.2](https://arxiv.org/pdf/2611.17748v1#page=27) · [#43967](https://github.com/the-omega-institute/trureturing/issues/43967)

## Motivation

An exponential multiple Riordan array has cyclic generating columns.
In residue $r$, its compressed block has weight $(\ell n+r)!$, its
own unit multiplier, and a substitution shared by every residue.
Conjugacy inside the multiple group must respect that shared
substitution.
[Equation (22) and Theorem 4.2](https://arxiv.org/abs/2611.17748v1) · [Precursor, Definition 2.1](https://arxiv.org/abs/2611.15801v1)

## Gap

The fiber-product theorem identifies the actual matrices and their
multiplication. The finite-power criterion in Theorem 4.9 gives
conditions on iterates and accumulated multipliers. The question
asks how the resulting conjugacy classes fit together across the
residues and which finite abstract groups can occur.

## Route

Normalize the substitution of each element of a finite subgroup by
its slope and average these substitutions over the subgroup. In
each residue normalize the multiplier by its constant coefficient
and average separately. Reindexing the sums by left translation
gives intertwining identities. The averages have unit
normalizations, so they form one conjugator for the whole subgroup.

Apply this to a cyclic subgroup to classify an individual finite-order
element. The slope and multiplier constants are conjugacy invariants
and determine a diagonal representative. Finite-order compressed
classes can be assembled with one common slope and the individual
multiplier constants. For the embedding criterion, simultaneous
diagonalization reduces the question to embeddings in $\ell+1$ copies
of the complex units. A coordinate projection has finite cyclic
image, so each coordinate contributes at most one generator.
Conversely, generators of the complex character group of a finite
abelian group separate its elements.

## Falsifier

A finite subgroup without a common diagonal conjugator, a tuple of
finite-order compression classes with common slope and no finite-order
lift, or a finite group contradicting the abelian and generator-rank
criterion would falsify the corresponding conclusion.

## Evidence

The Lean statement uses the raw exponential matrix carrier over
$\mathbb C$ and quantifies over every positive number of residues.
The cyclic symbols in that carrier give the columns of equation (22).
The underlying multiplication is the row-truncated ordinary matrix
product. The proof preserves the residue index of each multiplier.
[Lean theorem](../D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.lean)

## Triage

The theorem gives one conjugator with trivial parameters for each
finite subgroup. Conjugation by this element sends every subgroup
element to the diagonal array with its own parameter tuple. A
finite-order element is conjugate to the diagonal array of exactly
one tuple. Its diagonal entries are
$c_r\omega^n$ at index $\ell n+r$, and its exact order is the least
common multiple of the orders of $\omega,c_0,\ldots,c_{\ell-1}$.
The diagonal array has finite order exactly when every entry of its
parameter tuple is a root of unity. A tuple of finite-order compression
classes lifts exactly when the slopes agree. Each residue retains its
own multiplier constant.
An embedding exists exactly for finite abelian groups of generator
rank at most $\ell+1$. The positive-$\ell$ Lean statement also covers
one residue.

## ASSUMED-UNVERIFIED

The prior-work comparison covers the versions cited here. The primary
paper supplies the carrier and fiber-product law. Arévalo et al. treat finite order in the ordinary Riordan group.
He and Słowik treat involutions in the multiple Riordan group.
The inspected results leave the full compatible compression and finite
embedding classification outside their scope. Prior resolutions outside
these versions, including later revisions or other publications, and
the current text of issue #43967 remain unverified.
[Ordinary Riordan matrices, §4.2](https://arxiv.org/abs/2611.34651v1) · [Multiple Riordan involutions, §3](https://arxiv.org/abs/2612.03089v1)
