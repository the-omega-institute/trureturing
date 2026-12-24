---
bibkey: wesley2025improved
authors: William J. Wesley
year: 2025
title: "Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences"
doi: 10.5281/zenodo.15091079
url: https://math.colgate.edu/~integers/z29/z29.pdf
claim: "Conjecture 1 states Δ(F, 3; 4) = n(AP_F, 4; 2) = ∞."
strata_touched:
  - D5/S3/Arith/Additive/WesleyFibonacciFourColoring
  - D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance
license: citation-only
triage: anchor
---

# Wesley's Fibonacci coloring conjecture

## Four-term Fibonacci-gap progressions

William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*, INTEGERS 25 (2025), A29, gives the question in §4.3, Conjecture 1, p. 16. Its second conjunct is $n(AP_F,4;2)=\infty$. [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf) · [DOI](https://doi.org/10.5281/zenodo.15091079)

Section 1, pp. 1–2, defines $n(AP_D,k;r)$ as the least positive $N$ such that every $r$-coloring of $\{1,\ldots,N\}$ contains a monochromatic $k$-term arithmetic progression with common difference in $D$. Section 2, p. 3, sets $F=\{1,2,3,5,8,\ldots\}$ with $F_1=F_2=1$. Thus the scoped conjunct asks for a two-coloring on each finite initial interval that avoids four terms of one color with a positive Fibonacci common difference.

The accompanying Lean statement uses one coloring for all positive integers. Restricting that same coloring to each $[1,N]$ gives the published finite-interval conclusion and includes the empty interval at $N=0$. [Lean source](../../D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.lean)

## Verified locator

DataCite confirms the DOI record title, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*. The journal PDF locates Conjecture 1, second clause, in §4.3, p. 16, and the original definitions on pp. 1–3. Section 1, pp. 1–2, defines $n(AP_D,k;r)$, and §2, p. 3, defines $F$. [DOI 10.5281/zenodo.15091079](https://doi.org/10.5281/zenodo.15091079) · [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf)

## Three-term Fibonacci diffsequences

The first clause is $\Delta(F,3;4)=\infty$. Both primary versions give the same
displayed source statement:

> $\Delta(F,3;4) = n(AP_F,4;2) = \infty$.

The locators are arXiv:2211.05167v1, §4.3, Conjecture 11, p. 13, and INTEGERS **25**
(2025), A29, §4.3, Conjecture 1, printed p. 16. [arXiv v1](https://arxiv.org/abs/2211.05167v1) · [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf#page=16)

Section 1 defines $\Delta(D,k;r)$ as the least $N$ for which every $r$-coloring
of $[N]=\{1,\dots,N\}$ contains a monochromatic $k$-term $D$-diffsequence.
Its value is $\infty$ if no such $N$ exists. In a $D$-diffsequence each
consecutive gap can be chosen independently from $D$. The first clause
therefore requires a four-coloring of each $[N]$ that avoids monochromatic
triples with both consecutive gaps in $F$. [Problem dossier](../../Problems/wesley-2025-three-term-fibonacci-diffsequence.md)
