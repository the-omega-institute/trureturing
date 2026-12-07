---
slug: song-2026-cayley-problem-10-5
bibkey: song2026cayley
doi: 10.48550/arXiv.2612.04388
url: https://arxiv.org/abs/2612.04388v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result
---

# Song’s Problem 10.5

## Problem

For $m,\ell\ge 0$ with $m+\ell\ge 1$, Song asks whether multiset pointings suffice to express the recursive structure of the Cayley avoiders of $1^m2\,1^\ell$. A pointing of order $j$ chooses a size-$j$ multiset of positions. On a label set of size $p$ the multiplicity is $\binom{p+j-1}{j}$, with one empty multiset at order zero. The generating series of this pointing is required to be a rational linear combination of $x^iF^{(i)}$ for $i\le j$. [Song, arXiv v1, Problem 10.5](https://arxiv.org/html/2612.04388v1#S10.Thmtheorem5) · [Planning issue](https://github.com/the-omega-institute/trureturing/issues/40267)

## Motivation

The ordinal product records the minimum multiplicity as a suffix size. The prefix ranks retain the exact alphabet count after the minimum is deleted.

## Gap

Burstein and Mansour give the forced minimum block and binomial weight for ordinary words in §6.2, Theorem 13. Their Corollary 14 and the exact-alphabet conversion from Cerbai, Claesson, Ernst and Golab, Proposition 8.3, give counting equivalences among the splits of $r$. Song’s Proposition 5.6 gives the ordinal species equation for $1121$. The literature screen for the full natural equivalence is bounded. [Burstein and Mansour](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i2r3/pdf) · [Cerbai et al.](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p267.pdf) · [Song §5](https://arxiv.org/html/2612.04388v1#S5)

## Route

Write $r=m+\ell$ and $F=\operatorname{Cay}(1^m2\,1^\ell)$. On finite chains there is a natural equivalence
$$
 F\cong 1+
 \sum_{s=1}^{r-1}\left(\sum_{j=0}^{s}F^{\langle j\rangle}\right)⊙ E_s+
 \left(\sum_{j=0}^{r-1}F^{\langle j\rangle}\right)⊙ E_{\ge r}.
$$

Song’s ordinal product $⊙$ places the factors on the initial and final segments respectively. On the nonempty branch, delete the $s$ copies of the minimum and lower every other rank by one. Move the reduced word to the first $p=n-s$ labels by the increasing bijection. Record the insertion gaps in weakly increasing order, with initial and terminal sentinels $g_0=0$ and $g_{s+1}=p$. For $s\ge r$, avoidance of occurrences using the minimum is equivalent to $g_m=g_{s-\ell+1}$. The constant interval compresses to one entry or to its prescribed sentinel at either end. For $s<r$, keep every gap. The compressed list has length $t=\min(s,r-1)$. Remove its initial-gap marks to obtain a multiset on the prefix labels. A multiset of cardinality $j$ determines the removed $t-j$ marks, so expansion and reinsertion recover the original word. Increasing bijections preserve the cut, the ranks and the multiset. [Lean source](../D5/S3/Combinatorics/Permutation/Cayley/Song1015.lean)

## Falsifier

An avoider without a unique inverse, a pointed prefix without a preimage, or a failure under an increasing bijection would refute the equivalence. The cases with zero prefix size or pointing order and with one of the two exponents zero are included.

## Evidence

### Exact alphabet and pointing coefficients

For $a_{n,k}$ the count with exactly $k$ ranks, the empty alphabet contributes $a_{0,0}=1$ and $a_{n,0}=0$ for positive $n$. For $k\ge0$, the nonempty construction gives
$$
 a_{n,k+1}=\sum_{p=0}^{n-1}a_{p,k}
 \binom{p+\min(n-p,r-1)}{\min(n-p,r-1)} .
$$

At pointing order $j\ge1$, Vandermonde’s identity gives
$$
 F^{\langle j\rangle}(x)=
 \sum_{i=1}^j \binom{j-1}{j-i}\frac{x^i}{i!}F^{(i)}(x).
$$

The order-zero series is $F(x)$. The exact Lean checks identify the cardinal with the repository’s ranked avoider count and check the derivative series coefficientwise over $\mathbb Q$.

### A fixed reduction fiber and reversal

Fix a positive suffix size $s$, a prefix of length $p$, and a reduced avoider $v$ with exactly $k$ ranks. The fiber of minimum deletion over $v$ is equivalent to the multisets on the prefix of cardinality at most $t=\min(s,r-1)$. Padding by copies of the initial gap identifies those multisets with size-$t$ multisets on $p+1$ positions. This gives the fixed-fiber cardinality $\binom{p+t}{t}$, including $p=0$. The exact Lean application uses the fiber equivalence of the minimum-deletion map.

Reversal identifies the avoiders for $(m,\ell)$ and $(\ell,m)$ with a given length, exact alphabet size and full rank-multiplicity profile. The exact Lean application acts on the actual ranked avoiders and uses the occurrence criterion for the scattered pattern.

### Bivariate series

Define the generating function exponential in length and ordinary in exact alphabet size by
$$
 C_r(x,y)=\sum_{n,k\ge0}a_{n,k}y^k\frac{x^n}{n!}.
$$

Let $P_r(x)=\sum_{j=1}^{r-1}x^j/j!$ and $I_r(x,y)=\int_0^x(1-yP_r(t))^{-1}\,dt$. The coefficientwise differential equation is
$$
 (1-yP_r)\partial_x C_r=(1+y)C_r-1,\qquad C_r(0,y)=1.
$$

In the ordinary derivation, $I_r$ has zero constant term, so the series
$$
 C_r(x,y)=1+y\sum_{q\ge1}\frac{(1+y)^{q-1}I_r(x,y)^q}{q!}
$$
satisfies the equation by differentiation. Degree induction gives uniqueness. Each coefficient lies in $\mathbb Q[y]$ and admits evaluation at $y=-1$.

## Triage

The natural equivalence answers the species question for every positive sum of the two exponents. The accompanying exact checks cover multiset cardinalities, derivative coefficients, the exact alphabet recurrence, the fixed reduction fiber and fixed-profile reversal for swapped exponents. The closed bivariate expression has an ordinary proof.

## ASSUMED-UNVERIFIED

Completeness of the literature search remains unverified.
