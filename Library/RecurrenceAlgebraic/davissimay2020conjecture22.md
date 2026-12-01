---
bibkey: davissimay2020conjecture22
authors: Robert Davis and Greg Simay
year: 2020
title: Further Combinatorics and Applications of Two-Toned Tilings
doi: 10.48550/arxiv.2001.11089
url: https://arxiv.org/abs/2001.11089v1
claim: "Conjecture 2.2 gives a second binomial sum for tilings whose last s tiles are white. The printed sum holds for 1 <= s <= r+1 and has an empty range for s > r+1."
strata_touched:
  - D5/S3/Combinatorics/Geometry/MiuraRunCompositions
license: citation-only
triage: anchor
---

# Davis and Simay on the terminal-white tiling count

The arXiv record lists v1 only. Definition 1.1 gives the two-toned tiling model. Definition 2.1 is on preprint p. 3 and journal p. 302. The suffix generating function and Conjecture 2.2 appear on preprint p. 4 and journal pp. 303–304. Both editions give the upper index $r+1-s$ for every $s,r,n\ge1$. [arXiv version history](https://arxiv.org/abs/2001.11089v1) · [Journal, *The Fibonacci Quarterly* 58(4), 300–320](https://doi.org/10.1080/00150517.2020.12427572) · [Journal PDF](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=3)

The last $s$ tiles are white tiles of arbitrary positive length. Factoring the source series as $(1-x)^{r+1-s}(1-2x)^{-(r+1)}$ supplies the displayed sum when $1\le s\le r+1$. For $s>r+1$ its coefficient is a positive convolution, while the printed finite sum is empty. The exact five tilings at $(s,r,n)=(3,1,1)$ witness the discrepancy. [Solution and enumeration](../../Problems/davis-simay-2020-conjecture-2-2.md)

Arthur T. Benjamin, Phyllis Chinn, Jacob N. Scott and Greg Simay, *Combinatorics of Two-Toned Tilings*, *The Fibonacci Quarterly* 49(4), 290–297 (2011), give the same tiling statistic in §3. Identity 8 proves a different binomial sum for every $r,s\ge0$ and $n\ge1$. Identity 5 handles $s=0$, Identity 6 gives the suffix partial-sum recurrence and Identity 9 handles $s=r$. Davis and Simay reproduce Identity 8 immediately before the conjecture. [2011 primary PDF](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf#page=3) · [2020, p. 304](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=5)
