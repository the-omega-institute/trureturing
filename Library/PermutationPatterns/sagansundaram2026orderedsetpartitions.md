---
bibkey: sagansundaram2026orderedsetpartitions
authors: Bruce E. Sagan; Sheila Sundaram
year: 2026
title: Ordered set partition posets
doi: 10.48550/arXiv.2506.23355
url: https://arxiv.org/pdf/2506.23355v3#page=9
claim: "Question 2.5 asks whether either signed exact-descent formula for the ordered and unordered divisible partition Möbius numbers implies the other."
strata_touched:
  - D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence
license: citation-only
triage: anchor
---

# The two divisible-partition Möbius formulas

## Verified locator

Question 2.5 is in §2 on printed p. 9 and PDF page 9 of arXiv:2506.23355v3.
It asks, “Does one of these two results about the Möbius function imply
the other?” The preceding paragraph specifies the same exact descent set
in lengths $dm$ and $dm-1$. The DOI identifies the arXiv record, and the
page link selects the exact version. [Author v3, §2, p. 9](https://arxiv.org/pdf/2506.23355v3#page=9) ·
[arXiv DOI](https://doi.org/10.48550/arXiv.2506.23355)

## Formula sources and sign

For fixed $d\ge 1$ and $m\ge 1$, write $D_m=\{d,2d,\ldots,(m-1)d\}$.
Let $o_m,u_m$ be the Möbius numbers on the ordered and unordered
$d$-divisible partitions of $[dm]$, each with a fresh bottom. Let
$A_m,B_m$ count permutations of $[dm]$ and $[dm-1]$, respectively,
with exact descent set $D_m$.

- **Ordered.** Sagan–Sundaram Theorem 2.4(b) gives $o_m=E_{dm}^{(d)}$.
  Sagan’s *Generalized Euler numbers and ordered set partitions*,
  Theorem 3.1(e), gives $E_{dm}^{(d)}=(-1)^m A_m$ in this indexing.
  Sagan–Sundaram Theorem 2.2(b) prints $(-1)^n$. At $d=2,m=1$,
  equation (6) gives $E_2^{(2)}=-1$ and $A_1=1$.
  [Sagan–Sundaram, eq. (6)](https://arxiv.org/pdf/2506.23355v3#page=7) ·
  [Sagan–Sundaram, Theorem 2.2(b)](https://arxiv.org/pdf/2506.23355v3#page=8) ·
  [Sagan–Sundaram, Theorem 2.4(b)](https://arxiv.org/pdf/2506.23355v3#page=8) ·
  [Sagan, Theorem 3.1(e)](https://arxiv.org/pdf/2501.07692v1#page=8)
- **Unordered.** Stanley’s *Exponential Structures* treats the divisible
  partition posets in Example 2.4. Ehrenborg and Jung’s *The topology of
  restricted partition posets*, Example 3.2 and Corollary 5.4, give the
  explicit descent interpretation $u_m=(-1)^mB_m$. Their Theorem 4.2
  supplies the ordered face-complex description cited in Theorem 2.4(b).
  [Stanley, 1978, pp. 75–81](https://math.mit.edu/~rstan/pubs/pubfiles/37.pdf) ·
  [Ehrenborg–Jung, arXiv:1312.2036v1](https://arxiv.org/pdf/1312.2036v1)

The ordered poset at size zero is a singleton and $o_0=A_0=1$.
The finite proof includes $d=1$ with a fresh bottom. In particular
$u_m=B_m=0$ for $m>1$ in that case, since the old bottom forces the
Möbius vanishing and the last required descent is out of range.
[Author v3, p. 3](https://arxiv.org/pdf/2506.23355v3#page=3) ·
[Stanley, p. 81](https://math.mit.edu/~rstan/pubs/pubfiles/37.pdf#page=9)

## Generating functions and finite proof

For $F(x)=\sum_{j\ge0}x^{dj}/(dj)!$, equation (6) and Theorem 2.4(b)
give $O(x)=1/F(x)$, where $O(x)=\sum_{m\ge0}o_m x^{dm}/(dm)!$.
Stanley’s Example 2.4 and equation (8) give $U(x)=-\log F(x)$, where
$U(x)=\sum_{m\ge1}u_m x^{dm}/(dm)!$. Thus $O'=U'O$. The
coefficient of $x^{dm-1}/(dm-1)!$ gives the Möbius recurrence from
the classical formulas. [Sagan–Sundaram, eq. (6)](https://arxiv.org/pdf/2506.23355v3#page=7) ·
[Stanley, eq. (8) and Example 2.4](https://math.mit.edu/~rstan/pubs/pubfiles/37.pdf)

The Lean proof derives that recurrence by cutting an ordered partition
after the block containing its maximum. A cut at the maximum of an
exact-descent permutation gives the signed permutation recurrence.
The two triangular recurrences give both implications. Publication
priority for the finite proof remains unverified beyond the sources
checked for the question. [Question #44122](https://github.com/the-omega-institute/trureturing/issues/44122)
