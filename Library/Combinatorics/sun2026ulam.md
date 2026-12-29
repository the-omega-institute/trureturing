---
bibkey: sun2026ulam
authors: Yubo Sun, Xiaochen Zhao, Gennian Ge
year: 2026
title: "The Ulam diametric problem for permutations: structure, exact bounds, and stability"
doi: null
url: https://arxiv.org/abs/2612.40620v1
claim: "The first open problem asks for the exact maximum and extremal families of Ulam anticodes outside the specified lifted balls. The preceding example constructs 18 permutations at (n,d) = (5,2)."
strata_touched:
  - D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult
license: citation-only
triage: anchor
---

# The Ulam diametric problem for permutations

## Verified locator

The concluding remarks of arXiv v1, submitted 24 December 2026, give the
$(n,d)=(5,2)$ example and then list two open problems.
[arXiv v1](https://arxiv.org/abs/2612.40620v1)

The first item asks, for $1\le d<n$, for the exact maximum size and a
classification of extremal Ulam anticodes of diameter at most $d$ that are
contained in no lifted ball with $|C|+2r=d$, whenever such anticodes exist.

The authors' example consists of the permutations of $\{a,b,c,x,y\}$ in which
$x$ precedes $y$ and at least two of $a,b,c$ precede $x$. It has 18 members,
diameter two, and no common ordered triple. At $(5,2)$ the excluded containers
are cylinders fixing an ordered triple and radius-one Ulam balls. Each such
ball has 17 members, so the example gives a lower bound of 18 for this case.

## Repository result

For $(n,d)=(5,2)$, the repository's Lean theorem proves that the maximum is 18
and that the maximizers fall into exactly three classes under common symbol
relabelling and optional simultaneous reversal of positions.
[Lean theorem](../../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.lean#L22)
