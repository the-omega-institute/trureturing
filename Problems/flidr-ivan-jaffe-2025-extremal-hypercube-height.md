---
slug: flidr-ivan-jaffe-2025-extremal-hypercube-height
bibkey: flidr2025optimal
doi: 10.1016/j.disc.2026.115316
url: https://arxiv.org/abs/2509.26630v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation
---

# Flídr–Ivan–Jaffe Question 6 on extremal hypercube-height

## Problem

“For which finite posets P do we have that $h^*(P)=|P|-1$?” For a nonempty
finite poset, $h^*(P)$ is the least possible maximum cardinality of an
image set among induced embeddings in all finite Boolean lattices.
An embedding satisfies $x\le y$ exactly when the image of $x$ is
contained in the image of $y$. [Question 6, arXiv v2, §4, p. 6](https://arxiv.org/html/2509.26630v2#Thmtheorem6)

## Motivation

Order embeddings into products of chains motivate the nearby question
of embedding into a single Boolean cube while minimizing the size of
the largest set. [Poset product dimension](../Blueprint/D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.md)

## Gap

The known classification at $\dim_2(P)=|P|$ is in Theorem 20 of Bastide,
Hodor, La and Trotter, with a predecessor in Trotter's 1975 §3.
The height question asks for the equality case of a different
optimization over induced embeddings. [BHLT v1](https://arxiv.org/pdf/2510.00928v1) ·
[Trotter 1975](https://trotter.math.gatech.edu/papers/7.pdf)

## Route

Let $A_r$ and $C_t$ denote the $r$-point antichain and $t$-point chain,
respectively. Put $Z=C_2\sqcup A_2$ and $L_m=C_{m-1}\sqcup C_1$ for
$m\ge2$, where $\sqcup$ denotes disjoint union. The classified form is a
possibly empty ordinal stack of $A_3,A_4,Z,L_m$, followed by $C_t$ for
$t\ge1$ or $L_m$ for $m\ge2$. At a cut whose lower part has no greatest
element, delete the union of its image sets from each upper image.
If the poset has a greatest element, peel off greatest elements until the
remainder is empty or has no greatest element. The peeled points form a
nonempty chain suffix.
Otherwise the height bound $h^*(P)\le\dim_2(P)-1$ forces maximum
2-dimension at height equality, and the last block can be tested directly.

## Falsifier

Either a poset of the proposed form with a smaller admissible layer
bound, or a finite nonempty poset attaining the bound without an order
isomorphism of that form, would falsify the classification.

## Evidence

The frozen theorem `question6` gives the biconditional for every
nonempty finite poset. At the lower endpoints $C_1$ has height zero and
$L_2=A_2$ has height one. [Height classification](../Blueprint/D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.md)
[Preregistration #45927](https://github.com/the-omega-institute/trureturing/issues/45927)

## Triage

Tier 1. This is a numbered question in the 2025 preprint. The bounded
preregistration search located the dimension ingredients and the
published result for the neighboring cube-width question.
[Preregistration literature screen](https://github.com/the-omega-institute/trureturing/issues/45927)

## ASSUMED-UNVERIFIED

Priority outside the bounded literature search and the wording of the
journal full text remain unverified. [arXiv v2](https://arxiv.org/abs/2509.26630v2) ·
[Journal DOI](https://doi.org/10.1016/j.disc.2026.115316)
