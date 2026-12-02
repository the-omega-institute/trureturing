---
slug: amdeberhan-can-moll-2011-problem-3-6
bibkey: amdeberhancanmoll2011brokenbracelets
doi: 10.1137/110819925
url: https://arxiv.org/abs/1106.4693v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/GiacomelliLogConcaveConeNonconvex.logConcaveOp
---

# Infinite log-concavity of the necklace polynomials

## Problem

Tewodros Amdeberhan, Mahir Bilen Can and Victor H. Moll write in Problem 3.6 of arXiv:1106.4693v1, printed pp. 11–12, “The question proposed here is to prove that $N_t(y)$ is infinitely logconcave.” This asks whether every positive-index row of Equation (3.2) has nonnegative entries at every iterate of the operator
$$
L(a)_i=a_i^2-a_{i-1}a_{i+1}.
$$
The positive index $t$ is the polynomial degree and coefficients outside $0,ldots,t$ are zero. The author-hosted 2010 manuscript gives the question as Problem 3.7 on pp. 10–11. [Equation (3.2)](https://arxiv.org/pdf/1106.4693v1#page=10) · [Problem 3.6](https://arxiv.org/pdf/1106.4693v1#page=11) · [2010 manuscript](https://www.math.tulane.edu/~vhm/papers_html/par.pdf#page=10) · [Preregistration #38018](https://github.com/the-omega-institute/trureturing/issues/38018)

## Motivation

The first iterate tests ordinary log-concavity, which Theorem 3.5 establishes for these polynomials. Infinite log-concavity asks for preservation under arbitrarily many applications. The same local quadratic expression is used in the frozen Giacomelli cone example. Here the operator uses integer indices and an explicitly zero-extended finite row. [Theorem 3.5](https://arxiv.org/pdf/1106.4693v1#page=11) · [Related Lean formalization](../D5/S0/Certificates/GiacomelliLogConcaveConeNonconvex.lean)

## Gap

The first-iterate inequalities leave open the signs at later iterations. Cigler gives the same Losanitsch rows, and Curiel, Gross and Harris study their bracelet and partition enumeration. The bounded prior-art search in #38018 found no refutation or classification in those sources or the cited OEIS entry. [Cigler, §3.2](https://arxiv.org/pdf/1711.03340v1#page=9) · [Curiel–Gross–Harris, §2.2](https://arxiv.org/pdf/2202.01416v1#page=5) · [OEIS A034851](https://oeis.org/A034851) · [Preregistration #38018](https://github.com/the-omega-institute/trureturing/issues/38018)

## Route

For $t=2m$ with $mge1$, Equation (3.2) gives the first four coefficients $a_0=1$, $a_1=m$, $a_2=m^2$, and $3a_3=m(m-1)(2m-1)$. The formula includes the out-of-range zero at $m=1$. For $b=L(a)$ it gives $b_0=1$, $b_1=0$, and $3b_2=m^2(m^2+3m-1)>0$. Thus $L(b)_1=-b_2<0$.

For $t=2m+1$, the identity $N_{2m+1}=(1+X)N_{2m}$ gives $a_0=1$, $a_1=m+1$, $a_2=m(m+1)$ and $3a_3=m(2m^2+1)$ for $mge1$. Now $b_0=1$, $b_1=m+1$, and $3b_2=m(m+1)(m^2+3m-1)$. Consequently
$$
3L(b)_1=(m+1)(3+4m-3m^2-m^3).
$$
For $mge2$ we have $m^3ge4m$ and $3m^2>3$, so this entry is strictly negative.

At $t=1,3$ the respective rows $(1,1)$ and $(1,2,2,1)$ are nonnegative fixed points of $L$. Induction on the iteration count gives infinite log-concavity.

## Falsifier

At $t=2$, Example 3.1 gives $N_2=1+X+X^2$. The successive rows are $(1,1,1)$, $(1,0,1)$ and $(1,-1,1)$. The second iterate at index 1 contradicts the universal nonnegativity claim. [Example 3.1](https://arxiv.org/pdf/1106.4693v1#page=11)

## Evidence

In Lean, `necklace` is the half-sum in Equation (3.2) in $\mathbb{Q}[X]$ with natural quotient and remainder exponents, `row` is its integer-indexed coefficient sequence, and `L` is the displayed operator. The degree bound and preservation of the zero extension identify the finite-row test with the test on all integer indices. The paper requires nonnegativity at every iteration $j\le k$ for every $k$, which is equivalent to testing each $j\ge0$. The operator on rational sequences agrees with the paper's operator at every nonnegative input, including the input to the first failing iterate.

The private Lean lemmas `second_iterate_negative` and `classification` establish the two parity obstructions and the exact classification. The public theorem `result : Not claim` applies the classification at index two to refute the all-positive-index claim. [Lean source](../D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.lean) · [Library note](../Library/Algebra/amdeberhancanmoll2011brokenbracelets.md)

## Triage

**Refuted.** Exactly $N_1$ and $N_3$ are infinitely log-concave among the positive indices. For every other positive index the coefficient at index 1 is strictly negative on the second iteration. The first-iteration conclusion of Theorem 3.5 still holds. [Theorem 3.5](https://arxiv.org/pdf/1106.4693v1#page=11)

## ASSUMED-UNVERIFIED

Historical priority beyond the bounded search and the numbering and wording of the final SIAM full text remain unverified. The source claim here is pinned to arXiv v1. [Journal record](https://doi.org/10.1137/110819925) · [Preregistration #38018](https://github.com/the-omega-institute/trureturing/issues/38018)
