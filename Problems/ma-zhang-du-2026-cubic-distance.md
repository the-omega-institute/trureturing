---
slug: ma-zhang-du-2026-cubic-distance
bibkey: mazhangdu2026cubicresidue
doi: 10.48550/arXiv.2612.19877
url: https://arxiv.org/abs/2612.19877
triage: theorem
motivation_gids:
  - D5/S3/Arith/Coding/ExactResidueCodeMinimumDistance
---

# Ma–Zhang–Du’s double circulant cubic residue code distance

## Problem

Let $p$ be an odd prime congruent to $1$ modulo $3$. Let $s,t$ be odd
integers with $s\equiv1\pmod3$ and $4p=s^2+27t^2$, with the sign convention
of Lemma 1. For the binary code of Definition 1, does $d(C_P)=(p+2)/3$?
[Definition 1 and Lemma 1](https://arxiv.org/pdf/2612.19877v1#page=3) ·
[Conjecture 1](https://arxiv.org/pdf/2612.19877v1#page=12) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44862)

## Motivation

Computing minimum Hamming distance requires controlling the smallest
attainable weight of a nonzero word. The frozen exact minimum-distance
theorem for a residue-word code compares pairwise distance with maximal
coordinate agreement. Here the code is binary and systematic, and
linearity reduces pairwise distance to the weight of a nonzero codeword.
[Residue-word result](../D5/S3/Arith/Coding/ExactResidueCodeMinimumDistance.lean)

## Gap

The parameter equations determine class intersection counts. They do
not prevent cancellation in the binary cyclic product for a chosen
six-position message.

## Route

Use $R=\mathbb F_2[x]/(x^p-1)$ and $q=\sum_{i\in H_1}x^i$ with
$H_1=\langle\lambda^3\rangle$, the nonzero cubes in $\mathbb F_p$.
The systematic word is $(a,aq)$ and the weight is the sum of the two
coefficient-support cardinalities. In $R$, the coefficient at $k$ of
$aq$ is the sum of $a_iq_j$ over $i+j\equiv k\pmod p$, evaluated in
$\mathbb F_2$. The Lean proof derives this rule by reducing monomials
using $x^p=1$ and then checking the finite coefficient vectors.

## Falsifier

At $(p,s,t)=(37,-11,1)$, a nonzero $(a,aq)$ of weight below 13 falsifies
the conjecture. The signed parameters must also match a primitive
element in the paper’s class ordering.

## Evidence

The prime $37$ is odd and $37\equiv1\pmod3$. Both $-11$ and $1$ are odd,
$-11\equiv1\pmod3$, and $148=121+27$. With primitive element $5$,
the matrix with entries $|(H_{i+1}+1)\cap H_{j+1}|$, indexed by
$i,j=0,1,2$, has rows $(2,4,5)$, $(4,5,3)$, $(5,3,4)$.
Thus $(a,b,c)=(2,4,5)$ in Lemma 1 and $9a=18$, $18b=72$, $18c=90$
match its equations at these signed parameters.

The following supports use indices starting at zero.

| Polynomial | Support |
| --- | --- |
| $q$ | $1,6,8,10,11,14,23,26,27,29,31,36$ |
| $a$ | $1,10,11,26,27,36$ |
| $aq$ | $9,12,16,21,25,28$ |

The word has weight $6+6=12$, so $d(C_P)\le12<13$.
[Lean source](../D5/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation.lean)

## Triage

The refutation requires only the upper bound at $p=37$.
Shi–Bian–Solé’s Example 4.3 already reports a $[74,37,12]$ code for
the two-class generator with parameter $(0,1,0,1)$. In the class
ordering above, its generator in the quotient is $q^6=1_{H_1}+1_{H_3}$,
where each indicator denotes a coefficient vector. The identity
$q^7=1+\sum_{i=0}^{36}x^i$ identifies the even-weight subcodes by
swapping the two blocks. Independently, Shi–Bian–Özbudak–Solé’s
Remark 3.11 gives a lower bound of 6 at 37 for the one-class code.
[Example 4.3](https://hal.science/hal-04941730/document) ·
[Remark 3.11](https://hal.science/hal-04965260/document)

## ASSUMED-UNVERIFIED

The Lean refutation establishes $d(C_P)\le12$. The equality $d(C_P)=12$
was checked by a separate finite search and has no Lean lower-bound
certificate here. Publication priority beyond the bounded literature
search remains unverified.
