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
  For $d\ge2$, Sagan’s *Generalized Euler numbers and ordered set
  partitions*, Theorem 3.1(e), gives $E_{dm}^{(d)}=(-1)^m A_m$ after
  renaming Sagan’s index $n$ to $m$. The exponent $n$ in
  Sagan–Sundaram Theorem 2.2(b) is a typographical error. At $d=2,m=1$,
  the reciprocal of $1+x^2/2!+\cdots$ in equation (6) has coefficient
  $-1/2!$ at $x^2$, so $E_2^{(2)}=-1$. Here $D_1=\varnothing$ and
  $A_1=1$, while the printed sign with $n=dm=2$ gives $+1$.
  [Sagan–Sundaram, eq. (6)](https://arxiv.org/pdf/2506.23355v3#page=7) ·
  [Sagan–Sundaram, Theorem 2.2(b)](https://arxiv.org/pdf/2506.23355v3#page=8) ·
  [Sagan–Sundaram, Theorem 2.4(b)](https://arxiv.org/pdf/2506.23355v3#page=8) ·
  [Sagan, Theorem 3.1(e)](https://arxiv.org/pdf/2501.07692v1#page=8)
- **Ordered at $d=1$.** Equation (6) is
  $\sum_{m\ge0}E_m^{(1)}x^m/m!=1/\exp(x)=\exp(-x)$, hence
  $E_m^{(1)}=(-1)^m$. The decreasing permutation of $[m]$ is the
  unique permutation with exact descent set $\{1,\ldots,m-1\}$, so
  $A_m=1$ and $o_m=(-1)^mA_m$ for each $m\ge1$.
  [Sagan–Sundaram, eq. (6)](https://arxiv.org/pdf/2506.23355v3#page=7) ·
  [Sagan–Sundaram, Theorem 2.4(b)](https://arxiv.org/pdf/2506.23355v3#page=8)
- **Unordered.** Stanley’s *Exponential Structures* treats the divisible
  partition posets by specializing Example 2.4 to the family of ordinary
  partition lattices. For $d\ge2$, Ehrenborg and Jung’s *The topology of
  restricted partition posets*, Example 3.2 and Corollary 5.4, give the
  explicit descent interpretation $u_m=(-1)^mB_m$. For the ordered side,
  Sagan–Sundaram’s proof of Theorem 2.4(b) identifies the dual face lattice of
  the complex for the composition $(d,\ldots,d)$. Ehrenborg–Jung’s Theorem 4.2
  describes the spanning facets of that complex.
  [Stanley, *Studies in Applied Mathematics* 59 (1978), pp. 73–82, Example 2.4 at pp. 75–76](https://doi.org/10.1002/sapm197859173) ·
  [Ehrenborg–Jung, arXiv:1312.2036v1](https://arxiv.org/pdf/1312.2036v1)

The ordered poset at size zero is a singleton and $o_0=A_0=1$.
For $d=1$ the unordered poset has a fresh bottom below its original
bottom. Thus $u_m=B_m=0$ for $m>1$. The original bottom forces the
Möbius vanishing, and $m-1$ is out of range as a descent position in a
permutation of length $m-1$. At $m=1$, the unordered poset is a
two-element chain and the permutation is empty, so $u_1=-1$ and $B_1=1$.
[Author v3, p. 3](https://arxiv.org/pdf/2506.23355v3#page=3) ·
[Stanley, p. 81](https://doi.org/10.1002/sapm197859173)

## Generating functions and finite proof

For $F(x)=\sum_{j\ge0}x^{dj}/(dj)!$, equation (6) and Theorem 2.4(b)
give $O(x)=1/F(x)$, where $O(x)=\sum_{m\ge0}o_m x^{dm}/(dm)!$.
For the divisible partition family, Stanley’s Example 2.4 gives the
denominator sequence $M(m)=(dm)!/(m!(d!)^m)$. Substituting $x^d/d!$
for Stanley’s series variable in equation (8) gives $U(x)=-\log F(x)$,
where $U(x)=\sum_{m\ge1}u_m x^{dm}/(dm)!$. Thus $O'=U'O$. The coefficient
of $x^{dm-1}/(dm-1)!$ gives the Möbius recurrence from the classical
formulas. [Sagan–Sundaram, eq. (6)](https://arxiv.org/pdf/2506.23355v3#page=7) ·
[Stanley, Example 2.4 at pp. 75–76 and eq. (8) at p. 80](https://doi.org/10.1002/sapm197859173)

The Lean proof derives that recurrence by cutting an ordered partition
after the block containing its maximum. A cut at the maximum of an
exact-descent permutation gives the signed permutation recurrence.
The two triangular recurrences give both implications.

## Literature and issue status

Question 2.5 is posed in the cited v3. The cached citation screen
found no explicit answer to Question 2.5 in the five full texts it
checked. Rossi’s §8 addresses Question 2.8 on EL-labeling. Publication
priority for the finite proof and the status of any later revision or
erratum remain unverified. The local preregistration names issue
#44122. The live issue body, status, and timing relative to the first
probe remain unverified. [Question 2.5](https://arxiv.org/pdf/2506.23355v3#page=9) ·
[OpenAlex citation query](https://api.openalex.org/works?filter=cites:W4416513680) ·
[Rossi, §8](https://arxiv.org/abs/2611.25741) ·
[Preregistration #44122](https://github.com/the-omega-institute/trureturing/issues/44122)
