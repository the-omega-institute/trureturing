---
slug: koizumi-liu-2026-cyclotomic-magnitude-45729
bibkey: koizumiliu2026magnitude
doi: 10.48550/arXiv.2604.03718
url: https://arxiv.org/abs/2604.03718v5
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation
---

# Koizumi–Liu cyclotomic magnitude poles

## Problem

For a real central arrangement $A$ of rank $r$ and size $n$, write its magnitude in reduced form $P(q)/Q(q)$. Conjecture 7.1(1) asserts for odd $r\ge 3$ that the tope graph fails to be vertex-transitive if and only if $\Phi_{2n}(q)$ divides $Q(q)$. Conjecture 7.1(2) makes the same assertion with $\Phi_n(q)$ for even $r\ge 4$. Both statements permit reducible arrangements and nonsimplicial chambers. [Version 5, p. 28](https://arxiv.org/pdf/2604.03718v5#page=28) · [Original version, p. 18](https://arxiv.org/pdf/2604.03718v1#page=18) · [Issue #45729](https://github.com/the-omega-institute/trureturing/issues/45729)

## Falsifier

Use the $t+4$ distinct hyperplanes defined by $x_1,x_2,x_3,-x_1-x_2-x_3,y_1,\ldots,y_t$ in $\mathbb R^{3+t}$. The coordinate forms give rank $3+t$. The strict sign cells are exactly the connected components of the complement. Every nonempty proper positive subset of the first four slots is realized by a sum-zero vector, and the last $t$ signs are independent. The common facets correspond exactly to flips of one sign.

## Evidence

The tope graph is the punctured four-cube times the $t$-cube, with shortest distances given by Hamming distances. Vertices with one or two positive base signs have unequal degree, and the extra coordinates contribute the same increment. Solving the compressed similarity rows gives
$$
\operatorname{Mag}(A_t,q)=
\frac{2^t(14-20q+14q^2)}{(1+q)^{t+2}(1+q^4)}.
$$
The similarity determinant is nonzero because its evaluation at zero is one. The reduced denominator divides the displayed denominator. Any root of that denominator has eighth power one, which excludes primitive roots of orders five and twelve.

## Triage

At $t=2$, the six-hyperplane arrangement has rank five and no $\Phi_{12}$ factor. At $t=1$, the five-hyperplane arrangement has rank four and no $\Phi_5$ factor. Both tope graphs fail to be vertex-transitive. The Lean result negates the disjunction of the two universal equivalences, using a separate literal negation for each clause. The reverse implications lie outside this Lean result.

The formula follows from the published Example A.2 and Proposition 3.4. Example 2.27 identifies the base graph and Theorem 3.3 supplies a general constraint on its poles. [Versioned source](https://arxiv.org/pdf/2604.03718v5)
