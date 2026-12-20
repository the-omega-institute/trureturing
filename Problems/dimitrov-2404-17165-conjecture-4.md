---
slug: dimitrov-2404-17165-conjecture-4
bibkey: dimitrov2024inequalities
doi: 10.1007/s10986-024-09655-x
url: https://arxiv.org/pdf/2404.17165v1#page=14
triage: theorem
motivation_gids:
  - D5/S3/PrimeGaps/HilliardSquareIntervalPrimeCountEventualIncreaseRefutation
---

# Dimitrov's Conjecture 4 on the prime-counting Hölder inequality

## Problem

> **Conjecture 4.** Let $1/p+1/q=1$ with $p,q>1$. There exists sufficiently large natural number $n_0$, such that for all $x,y\ge n_0$ the inequality
> $$\pi(xy)\le [\pi(x^p)]^{1/p}[\pi(y^q)]^{1/q}$$
> holds.

The source uses the inclusive count of primes. The model quantifies over real $p,q,x,y$, with a natural $n_0$ allowed to depend on $p,q$. For a real cutoff, $\pi$ counts primes up to its natural floor. The integer witnesses refute the inequality under either reading of the input domain. [ArXiv v1, §7.3, p. 14](https://arxiv.org/pdf/2404.17165v1#page=14)

## Motivation

The Hölder inequality would constrain the count at a product by the counts at two powers. At $p=q=2$ and neighboring inputs $n-1,n+1$, it imposes local log-convexity on square cutoffs because $n^2$ is composite. The related frozen Hilliard calculation concerns counts in $(n^2,n^2+n]$ and illustrates a separate obstruction to eventual growth. [Hilliard dossier](oeis-a089610-square-interval-prime-count-eventual-increase-refutation.md)

## Gap

Tier 1 applies to this focused named conjecture in the 2024 survey. The bounded literature and repository screen identified no earlier settlement of the stated inequality. Bertrand's postulate supplies a strict increase between square cutoffs. The proof needs a finite log-convexity argument that turns this increase into a contradiction in a window proportional to the threshold. [#45711](https://github.com/the-omega-institute/trureturing/issues/45711) · [Literature note](../Library/PrimeGaps/dimitrov2024inequalities.md)

## Route

For $N\ge2$, Bertrand supplies a prime $r$ with $N^2<r\le2N^2$. For $m=\lfloor\sqrt{r-1}\rfloor$, the inclusive square counts increase strictly between $m$ and $m+1$, and $11m<16N$. If the conjectured local inequalities hold throughout the window, the positive counts form a log-convex block from $m$ to $11m$. Their positive integer increments grow by at least one per step, forcing the count at $(6m)^2$ above $11m^2$. The ratio inequalities bound the square of the midpoint count by $\pi(m^2)\pi((11m)^2)\le (11m^2)^2$, a contradiction.

## Falsifier

A purported valid threshold even for $p=q=2$ is falsified by choosing $N=\max(2,n_0)$ and using the resulting $x=n-1$, $y=n+1$. Both inputs are at least $n_0$, and the strict squared comparison reverses the source inequality after taking square roots of nonnegative counts.

## Evidence

The Lean module `D5/S3/PrimeGaps/DimitrovConjectureFour.lean` proves `result : ¬ claim`. Its private `counterexamples` theorem establishes, for every natural $N\ge2$,

$$\exists n\in\mathbb N,\quad N<n<16N\quad\text{and}\quad \pi((n-1)^2)\pi((n+1)^2)<\pi(n^2-1)^2.$$

The private `counterexamples_at_two` converts this bound into integer witnesses above every natural threshold. The checked proof uses the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Preregistered statement and proof idea](https://github.com/the-omega-institute/trureturing/issues/45711)

## Triage

- **Proved.** The conjugate pair $(2,2)$ fails beyond every threshold. Local log-convexity following a strict increase would force incompatible growth and midpoint bounds.
- **Unresolved here.** The best window constant, other conjugate pairs, and the separate Conjectures 3 and 5 in §7.3 remain outside the result. The proof refutes the universal requirement in Conjecture 4.

## ASSUMED-UNVERIFIED

The version-of-record text and global publication priority remain unverified. Springer exposed the article metadata and references. OpenAlex's citing-work list returned HTTP 429. The inspected citation, search, and repository surfaces bound the scope of the prior-art screen. [Literature note](../Library/PrimeGaps/dimitrov2024inequalities.md)
