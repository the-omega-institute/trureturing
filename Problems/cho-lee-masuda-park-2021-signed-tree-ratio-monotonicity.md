---
slug: cho-lee-masuda-park-2021-signed-tree-ratio-monotonicity
bibkey: cho2021enumeration
doi: 10.48550/arXiv.2106.12788
url: https://arxiv.org/abs/2106.12788v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/UnorderedTrees/ParentTree.code_eq_iff_iso
---

# Global monotonicity of the signed rooted-tree ratios

## Problem

Question 4.5 in Cho, Lee, Masuda, and Park, *On the Enumeration of Fano
Bott Manifolds*, arXiv:2106.12788v1, asks whether the sequences
$t_n/t_{n-1}$ and $f_n/f_{n-1}$ are increasing and bounded above by $4$.
The tree-monotonicity clause asks whether $t_n/t_{n-1} \le t_m/t_{m-1}$
for all integers $2 \le n \le m$, taking the weak reading of increasing.
Here $t_n$ counts connected signed rooted trees on $n$ vertices up to rooted
sign-preserving isomorphism and the flips of all edges from one vertex to
its children. [Question 4.5](https://arxiv.org/pdf/2106.12788v1#page=7)

## Motivation

Rooted isomorphism already admits a recursive branch classification, as
captured by `ParentTree.code_eq_iff_iso` for unsigned trees. In the signed
setting the branches first split by the signs of their edges to the root.
The root flip makes the two sign classes interchangeable.

## Gap

The tree row of Table 1 already gives a decrease inside the range where
the text claims increase. The formal derivation counts the source
equivalence classes independently, accounting for flips below the root.
The forest monotonicity clause concerns $f_n$. Kim and Park's Theorems 1.2–1.3
give the upper bound of four and eventual increase for both sequences.
[Table 1](https://arxiv.org/pdf/2106.12788v1#page=8)
[Kim and Park, arXiv:2612.15972v1](https://arxiv.org/abs/2612.15972v1)

## Route

Use rooted parent trees on `Fin n`, with the sign of an edge stored at its
nonroot endpoint. Quotient by finite chains of rooted sign-preserving
isomorphisms and single-vertex flips. A chain is equivalent to one rooted
isomorphism and a Boolean flip mask on the parents. Recursively encode
each root by its unordered pair of multisets of child classes. The
vertex realization uses a disjoint copy of every child occurrence.
Every tree fits the height bound $n$, and the code agrees on two
realizations exactly when they are related by the generating moves.
Enumerate the recursive codes at sizes two, three, and four, then
transfer their cardinalities to the source quotient.

## Falsifier

Two increasing indices $n<m$ with $t_m/t_{m-1}<t_n/t_{n-1}$ falsify the
assertion. The witness is $n=3$ and $m=4$.

## Evidence

The compiled cardinalities of the source quotient are $t_2=1$, $t_3=3$, and $t_4=7$. They give
$t_4/t_3=7/3<3=t_3/t_2$. In the zero-based ratio sequence
$\mathrm{ratio}(i)=t_{i+2}/t_{i+1}$ these are indices 2 and 1.
[Table 1](https://arxiv.org/pdf/2106.12788v1#page=8)

## Triage

`theorem`. The published question has a finite counterexample to its
global connected-tree monotonicity clause. The strict interpretation
also fails. The global forest-ratio question is outside this refutation.

## ASSUMED-UNVERIFIED

Publication priority for the explicit early decrease has not been determined.
