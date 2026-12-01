---
slug: davis-simay-2020-conjecture-2-2
bibkey: davissimay2020conjecture22
doi: 10.48550/arxiv.2001.11089
url: https://arxiv.org/abs/2001.11089v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/MiuraRunCompositions
---

# The exact range of Davis–Simay Conjecture 2.2

## Problem

For nonnegative integers $r,n,s$, let $a_s(r,n)$ count ordered tilings of a strip of $n+r+s$ cells with exactly $r$ indistinguishable red unit squares and white tiles of arbitrary positive integral lengths. The last $s$ tiles must be white. For $s=0$ this is the unrestricted two-toned count $a(r,n)$. White tiles have total length $n+s$, and each white tile of length greater than one occupies a single position in the ordered tile list. [Source note](../Library/RecurrenceAlgebraic/davissimay2020conjecture22.md)

Conjecture 2.2 states that for every $s,r,n\ge1$, with $m=r+1-s$,

$$
a_s(r,n)=2^{n-m}\sum_{j=0}^{m}\binom{m}{j}\binom{n+r-j}{n}.
$$

The sole arXiv version and the journal edition agree on the definition, the quantifiers and both binomial entries. The sum is over the integers $j$ with $0\le j\le m$. The factor $2^{n-m}$ is rational when $n<m$. [arXiv v1, pp. 3–4](https://arxiv.org/pdf/2001.11089v1#page=3) · [Journal, pp. 302–304](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=3)

## Motivation

The source gives a generating function and, just before the conjecture, a different closed sum that was already proved in 2011. The conjecture asks for a second binomial expansion. The count of positive ordered lengths in the earlier proof is the same stars-and-bars count used for positive length vectors in the frozen library. [Benjamin–Chinn–Scott–Simay, Identity 8](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf#page=5) · [Positive length vectors](../D5/S3/Combinatorics/Geometry/MiuraRunCompositions.lean)

## Gap

The printed range includes $s>r+1$, where the finite sum has no terms. This remains true if binomials are extended to negative upper entries. Even the signed convention that defines a reversed sum as minus the sum over the intervening indices gives zero at the witness bounds $0,-1$, since no integer lies strictly between $-1$ and $0$. The generating function supports a finite binomial expansion in the range $s\le r+1$ and a positive convolution beyond it.

## Route

### Generating function from the tilings

Remove the last $s$ white tiles and keep their lengths in order. Split the remaining prefix at the $r$ red squares. This gives $r+1$ ordered white blocks, each possibly empty. Conversely, insert a red square between each pair of consecutive blocks and append the recorded white tiles. The block lengths together with the excess of each suffix length over one sum to $n$.

One white tile has generating series $W=x/(1-x)$ by length, so the series of a white block is $1/(1-W)=(1-x)/(1-2x)$. Each suffix excess contributes $1/(1-x)$. Their product is the generating function printed in §2.

$$
G_{s,r}(x)=\sum_{n\ge0}a_s(r,n)x^n
  =\frac{1}{(1-x)^s}\left(\frac{1-x}{1-2x}\right)^{r+1}
  =\frac{(1-x)^m}{(1-2x)^{r+1}}.
$$

All inverses are of series with constant term one. For an integer $e\ge1$, multiplying $e$ copies of the geometric series gives $[x^h](1-cx)^{-e}=c^h\binom{h+e-1}{h}$ for $h\ge0$, since the choices of exponents form a weak composition of $h$ into $e$ parts. For $e=0$, the series is $1$. In particular $a_s(r,0)=1$. [Davis–Simay, §2](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=4)

### The printed expression for $1\le s\le r+1$

Here $0\le m\le r$. Apply the binomial theorem to $2(1-x)=1+(1-2x)$ and divide by $(1-2x)^{r+1}$.

$$
2^mG_{s,r}(x)=\sum_{j=0}^{m}\binom{m}{j}(1-2x)^{-(r+1-j)}.
$$

Each inverse exponent $r+1-j$ is at least one. Coefficient extraction gives the denominator-cleared identity

$$
2^m a_s(r,n)=2^n\sum_{j=0}^{m}\binom{m}{j}\binom{n+r-j}{n}.
$$

This holds for every $r,n\ge0$ and $1\le s\le r+1$. In particular, for $n<m$ the factor $2^{n-m}$ in the original display is handled by dividing by $2^m$. At $(s,r,n)=(1,2,1)$ it gives $(3+4+1)/2=4$. At $s=r+1$ only $j=0$ contributes, recovering the source's $2^n\binom{n+r}{n}$. At $s=r\ge1$, the two summands give $2^{n-1}\bigl(\binom{n+r}{n}+\binom{n+r-1}{n}\bigr)$, the diagonal identity in §2. [Journal, pp. 303–304](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=4)

There is also a formula with integer summands and no negative powers. Rewrite $G_{s,r}(x)$ as $(1-2x)^{-s}\bigl(1+x/(1-2x)\bigr)^m$. The term indexed by $k$ has the factor $x^k(1-2x)^{-(s+k)}$, so

$$
a_s(r,n)=\sum_{k=0}^{\min(m,n)}
  \binom{m}{k}\binom{n+s-1}{n-k}2^{n-k}.
$$

At $s=0$ the binomial expansion of $2^{r+1}G_{0,r}$ still holds. Its term $j=r+1$ is the constant $1$. For $n\ge1$ it contributes zero, which leaves the upper bound $r$ in the 2011 Identity 5. For $n=0$ that term contributes one, restoring $2^{r+1}$ from the sum of the earlier terms $2^{r+1}-1$. This accounts for the all-red board at $s=n=0$, including the empty board when $r=0$. [2011 Identity 5](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf#page=3)

### A positive formula for $s>r+1$

Put $d=s-r-1\ge1$. The product of $(1-x)^{-d}$ and $(1-2x)^{-(r+1)}$ gives, for every $r,n\ge0$,

$$
a_s(r,n)=\sum_{k=0}^{n}
  \binom{d+k-1}{k}\,2^{n-k}\binom{n-k+r}{r}.
$$

Each term comes from multiplying degree $k$ of the first factor by degree $n-k$ of the second. At the five-tiling witness the terms are $4$ and $1$. Equivalently one may use the generalized binomial theorem in $x$ for $(1-x)^m$, with coefficient $(-1)^k\binom{m}{k}$. For $m=-d$, that coefficient is $\binom{d+k-1}{k}$. The bound $k\le n$ comes from coefficient extraction.

## Falsifier

Take $(s,r,n)=(3,1,1)$. The strip has five cells and total white length four. With four white tiles, all are unit squares, and the single red square must be first or second. With three white tiles, their lengths are the three permutations of $(1,1,2)$ and the red square must come first. At least three whites are required, and four is the most the white length permits. Writing $R$ for the red square and each digit for the length of one white tile, the complete list is

$$
R1111,\quad 1R111,\quad R112,\quad R121,\quad R211.
$$

Thus $a_3(1,1)=5$. The printed right-hand side is $4$ times the empty sum from $j=0$ to $-1$, hence zero. Table 3 in both editions gives another witness, $a_4(2,1)=7$. In fact, for every $s>r+1$ in the printed domain there is a tiling with all red squares followed by $n+s$ white unit tiles. Its existence makes the left-hand side positive while the sum is empty. [arXiv v1, Table 3](https://arxiv.org/pdf/2001.11089v1#page=3) · [Journal, Table 3](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=4)

## Evidence

Benjamin, Chinn, Scott and Simay (2011) define the same terminal-white statistic. Their Identity 6 proves the partial-sum recurrence used by Davis and Simay. Their Identity 8, repeated in the 2020 article, gives

$$
a_s(r,n)=\sum_{j=0}^{n}\binom{n+s-1}{s+j-1}\binom{r+j}{r}
\qquad(r,s\ge0,\ n\ge1).
$$

For each $j$, choose $s+j$ positive white lengths of total $n+s$, then interlace the $r$ red squares with the first $j$ whites and append the suffix. When $s=j=0$ and $n\ge1$, there are no white compositions with zero parts so that term is zero. The earlier paper also proves the $s=0$ specialization in Identity 5 and the diagonal case $s=r$ in Identity 9. [2011, Identities 5–9](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf#page=3) · [Davis–Simay, pp. 303–304](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=4)

OEIS A000337 gives $a_3(1,n)=\mathrm{A000337}(n+1)=n\,2^{n+1}+1$ by shifting the generating function it attributes to Plouffe's 1992 dissertation. A055580 has generating function $1/((1-x)(1-2x)^3)$, hence gives $a_4(2,n)$ at index $n$. In A055252 the column-$k$ series is $x^k(1-x)^{2-k}/(1-2x)^3$, so its entry at row $n+s-1$, column $s-1$, gives $a_s(2,n)$ for $s\ge1$. The arXiv and journal papers label A055580 as a diagonal entry in Table 4, but its value $7$ at $n=1$ matches $a_4(2,1)$ in Table 3, while $a_4(4,1)=9$ in Table 5. [A000337](https://oeis.org/A000337) · [A055580](https://oeis.org/A055580) · [A055252](https://oeis.org/A055252) · [Journal, Tables 3–5](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=4)

The pinned Mathlib replay in Lean 4.35.0 checked the source tiling count against the exact five-element set, the signed integer interval and the negation of the printed universal equality. A separate replay checked the generating function for the tiling count, the denominator-cleared identity, the $s=0$ specialization for $n\ge1$ and the positive convolution for $s>r+1$. The independent coefficient proof also checked the integer-summand variant and an enumerator whose five-board equality has empty axiom closure. The replay used standard Lean axioms only and was performed outside the tracked formal library.

## Triage

Conjecture 2.2 as printed is refuted under the ordinary empty-sum convention. Within its positive-parameter domain the display holds exactly for $s\le r+1$. Above that range the positive convolution counts the same tilings. The compound event registered in #37679 is therefore proved. The issue identifies GitHub creator `loning` and coordinating Codex session `01a22da9-554c-7e13-b806-31c012dd442d` as the source of the candidate. The coordinator had already derived the range correction and enumerated the witness before the two recorded forecasts. The independent GPT-6 seats `ds22-forecast-range` and `ds22-forecast-tiles` each assigned probability $0.999$ to the compound event, giving binary Brier loss $0.000001$ per seat at settlement. [Issue and public settlement](https://github.com/the-omega-institute/trureturing/issues/37679) · [Immutable forecasts](https://github.com/the-omega-institute/trureturing/issues/37679#issuecomment-7314908309)

## ASSUMED-UNVERIFIED

The inspected 2011 paper, 2020 editions, OEIS entries and Mühle's citing paper did not furnish an earlier explicit correction of Conjecture 2.2 or a proof of its second expansion throughout $1\le s\le r+1$. Mühle's Lemma 2.4 restates the $s=0$ generating function and Proposition 3.3 gives a bijection for that unrestricted case. The 2009 Chinn–Simay paper is indexed and cited for $a(r,n)$, but its full text was unavailable through the consulted publisher and index pages. The bounded search leaves worldwide priority and the existence of an author-issued correction unverified. [Mühle, arXiv:2510.00226v1](https://arxiv.org/pdf/2510.00226v1#page=2) · [2009 publisher contents](https://combinatorialpress.com/cn/vol196/) · [zbMATH Zbl 1211.05016](https://zbmath.org/5778176)
