---
slug: jahari-alikhani-2015-square-friendship-limit-locus
bibkey: jaharialikhani2015generalizedfriendship
doi: 10.48550/arXiv.1501.05856
url: https://arxiv.org/abs/1501.05856v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/RatherBookRootRefutation.result
---

# Jahari–Alikhani Conjecture 2 on square-flower root limits

## Problem

Jahari and Alikhani’s Conjecture 2 states that “The limit of domination roots of $F_{4,n}$ is hyperbola.” The graph $F_{4,n}$ consists of $n\ge1$ squares sharing a single vertex, with their other vertices distinct. Use the ordinary domination polynomial $D_n(z)=\sum_S z^{|S|}$ over all dominating subsets. Under Definition 1, a point is a limit of roots if it is a root for all sufficiently large indices or is an accumulation point of the union of the zero sets. [Conjecture 2, p. 7](https://arxiv.org/pdf/1501.05856v1#page=7) · [Definition 1, p. 11](https://arxiv.org/pdf/1501.05856v1#page=11)

The exact finite limit set is $`\{0\}\cup H`$, with $`H=\{x+iy:(x+3/2)^2-y^2=1/4\}`$. The same set consists of limits of roots along strictly increasing indices. The origin is persistent and isolated, which makes the hyperbola-only assertion false under Definition 1. It is true for the accumulation set of distinct root locations and for limits of nonzero roots along strictly increasing indices. [Complete proof](../Library/Zeros/sokal2004chromatic.md)

## Motivation

The curve separates the two regions where different terms dominate the graph polynomial. The origin accounts for the difference between the source’s definition and accumulation of distinct locations. The related frozen book result uses the common $n=1$ graph $C_4$. For $n>1$ the books share an edge and the flowers share a vertex. [Frozen book result](rather-2026-book-domination-root-conjecture.md) · [Original square-flower source note](../Library/Zeros/jaharialikhani2015generalizedfriendship.md)

## Gap

The source gives a recurrence and poses the question. It applies Beraha–Kahane–Weiss to common-edge books in Theorem 10. The earlier triangle-friendship result uses $K_1+nK_2$ and has a different tie curve. The 2026 Zeydi Abdian–Alikhani author summary identifies its friendship family as $K_1+nK_2$ and its limit-curve result as a result for common-edge books. MathDB #329735 indexes the square-flower conjecture and lists no posted solution on the inspected page. [Original Theorem 10](https://arxiv.org/pdf/1501.05856v1#page=12) · [Triangle proof](https://arxiv.org/pdf/1401.2092v2#page=6) · [2026 author summary](https://zbmath.org/8238316) · [MathDB #329735](https://mathdb.com/p/329735)

## Route

The known hub split gives $D_n=z^n(zA^n+(A-2)^n-1)$ for $A=z^2+3z+3$. The bracket vanishes at zero. For the bases $A,A-2,1$, the first is uniquely dominant on $\operatorname{Re}A>1$ and the second on $\operatorname{Re}A<1$. At equality they tie for the maximum, including the three-way ties at $-1,-2$. The only uniquely dominant amplitude that vanishes does so at $0$. The source’s Theorem 9 and Sokal’s Theorem 1.5 yield the stated limits. A uniform Rouché estimate isolates the persistent zero, and the lower-limit property yields sequences of distinct nonzero roots at every point of $H$. [Full derivation](../Library/Zeros/sokal2004chromatic.md) · [Public graph formula, #37406](https://github.com/the-omega-institute/trureturing/pull/37406/files)

## Falsifier

A finite limit along strictly increasing indices outside $`\{0\}\cup H`$, or a point of $H$ with a neighborhood missing roots at infinitely many indices, would refute the zero-set limit statement. A sequence of nonzero roots tending to zero along unbounded indices would refute the isolation assertion. A single off-curve zero at a fixed index is compatible with the limit statement. [Exact hypotheses and disk estimate](../Library/Zeros/sokal2004chromatic.md#distinct-locations-and-nonzero-roots)

## Evidence

The source proof checks the graph enumeration against the one-square polynomial and the recurrence in Theorem 4. The previously verified Mathlib declarations `FriendRoots.squareFriendship_polynomial` and `FriendRoots.squareFriendship_eval` establish the graph formula. The exact asymptotic locus follows by classical application of the published limit theorem and the local isolation proof. [Proof and verification scope](../Library/Zeros/sokal2004chromatic.md) · [Original recurrence](https://arxiv.org/pdf/1501.05856v1#page=4)

## Triage

Theorem for the corrected exact set and the hyperbola-only accumulation set. Jahari and Alikhani posed the question, the graph formula is prior input, and the general limit criterion is due to Beraha, Kahane and Weiss. The candidate in #37410 identifies the dominant-base calculation for the square flowers. [Candidate #37410](https://github.com/the-omega-institute/trureturing/issues/37410) · [Limit theorem](https://arxiv.org/pdf/cond-mat/0012369v3#page=7)

## ASSUMED-UNVERIFIED

Literature priority remains undetermined. The publisher denied access to the full Zeydi Abdian–Alikhani article, so the scope of any additional results there remains unverified. Lean verification covers the graph identity. The analytic locus has a written proof and has no frozen resolution binding. [Prior work and scope](../Library/Zeros/sokal2004chromatic.md#prior-work-and-scope)
