---
slug: koizumi-liu-2026-cyclotomic-magnitude-45729
bibkey: koizumiliu2026magnitude
doi: 10.48550/arXiv.2604.03718
url: https://arxiv.org/abs/2604.03718v5
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result
---

# Koizumi–Liu cyclotomic magnitude poles

## Problem

For a real central arrangement $A$ of rank $r$ and size $n$, write its magnitude in reduced form $P(q)/Q(q)$. Conjecture 7.1(1) asserts for odd $r\ge 3$ that the tope graph fails to be vertex-transitive if and only if $\Phi_{2n}(q)$ divides $Q(q)$. Conjecture 7.1(2) makes the same assertion with $\Phi_n(q)$ for even $r\ge 4$. Both statements permit reducible arrangements and nonsimplicial chambers. [Version 5, p. 28](https://arxiv.org/pdf/2604.03718v5#page=28) · [Original version, p. 18](https://arxiv.org/pdf/2604.03718v1#page=18) · [Issue #45729](https://github.com/the-omega-institute/trureturing/issues/45729)

## Motivation

The conjectures index a factor by the total number of hyperplanes. Adjoining a coordinate hyperplane increases this number and changes rank parity, while the magnitude acquires only a possible pole at minus one.

## Gap

Example 2.27 identifies the base graph, Example A.2 gives its magnitude, and Proposition 3.4 gives direct-sum multiplicativity. Theorem 3.3 supplies the general constraint on the roots of the reduced denominator. These published results supply the numerical ingredients. The checked source and follow-ups contain no located explicit refutation of clauses (1)–(2). [Versioned source](https://arxiv.org/pdf/2604.03718v5)

## Route

Use the $t+4$ distinct hyperplanes defined by $x_1,x_2,x_3,-x_1-x_2-x_3,y_1,\ldots,y_t$ in $\mathbb R^{3+t}$. The coordinate forms give rank $3+t$. The strict sign cells are exactly the connected components of the complement. Every nonempty proper positive subset of the first four slots is realized by a sum-zero vector, and the last $t$ signs are independent. The common facets correspond exactly to flips of one sign.

## Falsifier

Take $t=2$ for the odd-rank clause and $t=1$ for the even-rank clause. In both cases the tope graph has unequal vertex degrees. The required cyclotomic index fails to divide eight, and any root of unity in the reduced denominator has order dividing eight.

## Evidence

The tope graph is the punctured four-cube times the $t$-cube, with shortest distances given by Hamming distances. Vertices with one or two positive base signs have unequal degree, and the extra coordinates contribute the same increment. Solving the compressed similarity rows gives
$$
\operatorname{Mag}(A_t,q)=
\frac{2^t(14-20q+14q^2)}{(1+q)^{t+2}(1+q^4)}.
$$
The similarity determinant is nonzero because its evaluation at zero is one. The reduced denominator divides the displayed denominator. Any root of that denominator has eighth power one, which excludes primitive roots of orders five and twelve.

## Triage

### What the settlement shows

- Lean proves the whole coordinate family has the stated graph and magnitude, with cyclotomic exclusion at the conjectured index for every $t\ge 1$. At $t=2$ the six-hyperplane arrangement has rank five and no $\Phi_{12}$ factor. At $t=1$ the five-hyperplane arrangement has rank four and no $\Phi_5$ factor.
- `KoizumiLiu.result` negates the disjunction of the two universal equivalences through a separate literal negation for each clause. The obstruction is the direct sum with independent coordinate hyperplanes. It preserves unequal degrees and leaves only possible denominator roots of orders two and eight.
- The reverse implications and versions restricted to irreducible arrangements lie outside this Lean result. The refutation targets clauses (1)–(2). The source's examples, multiplicativity theorem and general root-of-unity restriction apply to these witnesses.

## ASSUMED-UNVERIFIED

Full coverage of indexed citing works and publication priority remain unverified.
