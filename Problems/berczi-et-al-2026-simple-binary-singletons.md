---
slug: berczi-et-al-2026-simple-binary-singletons
bibkey: berczi2026coherentcolorings
doi: null
url: https://arxiv.org/abs/2612.26857v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Matroids/FiniteIntersection
---

# Simple binary matroids and coherent singleton coloring

## Problem

For every finite simple binary matroid on $E$ and distinct $x,y\in E$, does a partition of each of $E\setminus\{x\}$ and $E\setminus\{y\}$ into two independent sets imply a partition of $E$ into two classes whose restrictions after either deletion are independent? This is the simple binary clause at $k=2$. [Section 7, item 3](https://arxiv.org/pdf/2612.26857v1#page=23) · [#45144](https://github.com/the-omega-institute/trureturing/issues/45144)

## Motivation

The frozen finite matroid intersection theorem supplies a same-ground common-independence certificate and cut bound. Coherent independence likewise asks that one class be independent in each of two matroids on the same ground set, obtained by treating the respective marked element as a coloop. Coherent two-coloring adds the requirement that both classes come from a single partition. [Finite intersection](../Blueprint/D5/S3/Combinatorics/Matroids/FiniteIntersection.md) · [Definition 1.1](https://arxiv.org/pdf/2612.26857v1#page=4)

## Gap

The graphic theorem gives the positive singleton implication. Appendix A supplies a binary counterexample containing a parallel pair. Simplicity requires all representing columns over the two-element field to be nonzero and pairwise distinct. [Theorem 1.5](https://arxiv.org/pdf/2612.26857v1#page=5) · [Appendix A](https://arxiv.org/pdf/2612.26857v1#page=25)

## Route

The Lean claim quantifies over a finite ground type, an arbitrary finite coordinate dimension, and an injective family of nonzero binary columns. A finite binary representation admits such coordinates by taking a basis of the finite span of its columns. A set is independent exactly when its indexed columns are linearly independent over `ZMod 2`. Its complement gives the second color class. A partition of a deletion extends to complementary classes on $E$ by putting the deleted element into either class, then erasing it to recover the partition. The coherent conclusion uses the same complementary classes for the two erasures. The claim explicitly takes distinct marks. When the marks agree, the first deletion coloring suffices for both.

Each deletion of the witness leaves twelve columns. Two independent classes then have six columns each because independence gives a size bound of six. The smaller original class therefore has six elements and avoids both marks. For binary coefficients the support of a nonzero linear dependence is a nonempty subset with zero column sum. The coordinate sum of the six-bit labels is their bitwise XOR, so the kernel can check independence by checking those subset sums.

## Falsifier

Use columns labeled $1,2,4,7,8,11,13,15,16,17,32,33,48$ in $\mathbb F_2^6$, with the least significant bit as the first coordinate. The marks have labels 1 and 15.

| Deleted label | First basis | Second basis |
| --- | --- | --- |
| 1 | 2, 4, 8, 16, 17, 32 | 7, 11, 13, 15, 33, 48 |
| 15 | 1, 2, 4, 13, 33, 48 | 7, 8, 11, 16, 17, 32 |

There are $\binom{11}{6}=462$ six-element subsets avoiding both marks. The filter requiring independence of the smaller class and of each one-element deletion from its complement is empty by kernel reduction.

## Evidence

`D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result` proves the literal negation of `claim`. The witness invocation supplies distinctness of the indices 0 and 7. The axiom closure of the refutation consists of `propext`, `Classical.choice`, and `Quot.sound`. [Source locators](../Library/LinearAlgebra/berczi2026coherentcolorings.md)

## Triage

The refutation settles the simple binary clause. The same-class constraint on the two marks is proved by cardinality and rank, and the absence of an admissible smaller class is computed. The regular and paving clauses and the graphic question for $k\geq3$ remain outside this settlement. The paper's upper bound gives $\chi\leq3$ for this witness, so eliminating a coherent two-coloring yields $\chi=3$. [Theorem 1.3 and Definition 1.1](https://arxiv.org/pdf/2612.26857v1#page=4)

## ASSUMED-UNVERIFIED

Priority beyond the arXiv, Zenodo, OpenAlex, Crossref and repository searches recorded at preregistration remains unverified. [#45144](https://github.com/the-omega-institute/trureturing/issues/45144)
