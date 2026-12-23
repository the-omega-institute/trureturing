---
bibkey: weinstein2023fibonaccipartitions
authors: F. V. Weinstein
year: 2023
title: "On a theorem of J. Shallit concerning Fibonacci partitions"
doi: 10.46298/cm.10769
url: https://arxiv.org/abs/2009.03725v5
claim: "Conjecture 3.3 asks whether, for every finite interval of Fibonacci indices and every positive target, the three counts of distinct-part partitions by number of parts modulo three differ pairwise by at most one and at least two counts coincide."
strata_touched:
  - D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance
license: citation-only
triage: anchor
---

# On a theorem of J. Shallit concerning Fibonacci partitions

## Verified locator

F. V. Weinstein, *On a theorem of J. Shallit concerning Fibonacci partitions*,
Communications in Mathematics 30, no. 3, pp. 203–207. The issue imprint is
2022 and arXiv v5 is dated 6 January 2023. DOI 10.46298/cm.10769.
[DOI](https://doi.org/10.46298/cm.10769) · [arXiv:2009.03725v5](https://arxiv.org/abs/2009.03725v5)

Section 1 on printed p. 203 defines the sequence and the partitions.
Definition 2.2 on p. 204 defines the residue condition used in the determinant
argument. Theorem 2.6 on p. 205 proves it for the tridiagonal determinants.
Theorem 3.1 on p. 206 applies it to the unrestricted partition polynomial.
Conjecture 3.3 on p. 207 states the interval problem.
[Weinstein, arXiv:2009.03725v5, PDF pp. 1–5](https://arxiv.org/pdf/2009.03725v5#page=1)

## Source statement

Weinstein uses $f_1=1$, $f_2=2$, and $f_{k+2}=f_{k+1}+f_k$.
A partition is an unordered sum of distinct terms. For positive integers
$a\le b$ and $n>0$, let $r_i$ count partitions of $n$ using only
$f_a,\ldots,f_b$ with the number of parts congruent to $i$ modulo three.
Conjecture 3.3 asserts $r_i-r_j\le 1$ for every $i,j\in\{0,1,2\}$ and
$(r_0-r_1)(r_0-r_2)(r_1-r_2)=0$. The first condition bounds absolute
differences because both orders of each pair occur. The second says that
at least two counts coincide.
[Weinstein, §1, p. 203](https://arxiv.org/pdf/2009.03725v5#page=1) · [Conjecture 3.3, p. 207](https://arxiv.org/pdf/2009.03725v5#page=5)

## Related results

Shallit's Theorem 2 bounds the cyclic differences between the three
residue counts for partitions with all Fibonacci part sizes allowed. It
uses Berstel's transducer and a finite semigroup computation. Weinstein's
Theorem 3.1 proves that the unrestricted partition polynomial is
3-special. It uses the tridiagonal determinant result of Theorem 2.6 and
gives both pairwise balance and the vanishing product of differences for
those unrestricted counts.
[Shallit, arXiv:2007.14930v2, §6, Theorem 2, p. 7](https://arxiv.org/pdf/2007.14930v2#page=7) · [Weinstein, Definition 2.2, p. 204](https://arxiv.org/pdf/2009.03725v5#page=2) · [Theorem 2.6, p. 205](https://arxiv.org/pdf/2009.03725v5#page=3) · [Theorem 3.1, p. 206](https://arxiv.org/pdf/2009.03725v5#page=4)
