---
slug: fokam-souop-bitjoka-2026-double-star-problem-1
bibkey: fokamsouopbitjoka2026doublestar
doi: 10.48550/arXiv.2611.38607
url: https://arxiv.org/abs/2611.38607v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.result
---

# Fokam Souop–Bitjoka double-star arithmetic minima

## Problem

> Determine whether the two arithmetic functions $L_*(a,b)$ and $U(a,b)$ are equal for all positive integers $a,b$.

For positive $a,b$, set $F_h=h(2\lceil(a+b)/h\rceil-1+\lceil a/h\rceil+\lceil b/h\rceil)$ and $L_*(a,b)=\min_{1\le h<a+b} F_h$. Set $U(a,b)=\min_{A\ge a,\, B\ge b}\min\{3(A+B)-\gcd(A,B),5\max(A,B)\}$, with all indices integral. [Problem 1](https://arxiv.org/pdf/2611.38607v1#page=15) · [Definitions](https://arxiv.org/pdf/2611.38607v1#page=9)

## Motivation

The paper determines the same host-order invariant for complete multipartite graphs in Theorem 5.1. The repository's complete multipartite result proves the least order and its attainment by a cyclic host. [Theorem 5.1](https://arxiv.org/pdf/2611.38607v1#page=7) · [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.lean)

The rounded Kneser obstruction and the two enlargement constructions give the paper's sandwich $L_*(a,b)\le\eta(D_{a,b})\le U(a,b)$. Equality would determine the least finite abelian Cayley host order for every double star with positive leaf counts. [Theorems 6.1, 6.4 and 6.8](https://arxiv.org/pdf/2611.38607v1#page=7) · [Preregistration #37652](https://github.com/the-omega-institute/trureturing/issues/37652)

## Gap

Theorem 6.8 verifies the arithmetic equality for $1\le b\le a\le150$. Corollary 6.5 gives the exact host order when the smaller count divides the larger. Problem 1 asks for the unrestricted positive-pair identity. [Corollary 6.5 and Theorem 6.8](https://arxiv.org/pdf/2611.38607v1#page=9)

## Route

The value $F_1=3(a+b)-1$ is admissible. For $h\ge a+b$, all three ceilings are one, so $F_h=3h$ and $L_*\le F_h$ still holds. For any enlargement $(A,B)$, take $h=\gcd(A,B)$ and compare the ceilings to the integer quotients of the enlarged counts and their sum. This gives $L_*\le 3(A+B)-\gcd(A,B)$. Taking $h=\max(A,B)$ gives individual ceilings one and a sum ceiling at most two, so $L_*\le5\max(A,B)$.

Take a minimizing $h$ and write $p=\lceil a/h\rceil$, $q=\lceil b/h\rceil$ and $r=\lceil(a+b)/h\rceil$. The ceiling inequalities give $r\le p+q\le r+1$. In the branch $p+q=r+1$, the term is $3hr\ge3(a+b)>F_1$, contradicting minimality. Hence $r=p+q$. The enlargement $(hp,hq)$ has both counts divisible by $h$, so its gcd branch is at most $3hr-h=F_h$.

## Falsifier

A positive pair with unequal attained values would refute the claim. Both minima have witnesses. The denominator set contains one, and the enlargement set contains the original pair and takes values in the well-ordered natural numbers.

## Evidence

The Lean theorem `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.result` proves the equality over all positive natural-number inputs. The definitions take the natural-number infima of the paper's exact value sets, and the proof establishes attainment of each. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.lean) · [Library note](../Library/FiniteGroups/fokamsouopbitjoka2026doublestar.md)

## Triage

Tier 1. The arithmetic claim is proved for every ordered pair of positive inputs.

### What the settlement shows

The minimizing ceiling always adds exactly, so rounding up each leaf count produces an enlargement that attains the common value. This also accounts for the lower endpoint $(1,1)$, where the only admissible denominator is one. The general arithmetic identity extends the finite agreement in Theorem 6.8. With the paper's graph sandwich it yields the exact abelian Cayley host order, including inputs outside the finite table. [Theorems 6.1, 6.4 and 6.8](https://arxiv.org/pdf/2611.38607v1#page=7)

## ASSUMED-UNVERIFIED

Historical priority beyond the literature covered by the preregistration remains unverified. The graph consequence uses the published graph bounds. [Preregistration #37652](https://github.com/the-omega-institute/trureturing/issues/37652)
