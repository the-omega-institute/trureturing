---
slug: barry-2021-rueppel-hankel-conjecture-10
bibkey: barry2021generalizedrueppel
doi: 10.48550/arXiv.2107.00442
url: https://arxiv.org/abs/2107.00442v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hankel/BarryConjecture10.barry_conjecture_10
---

# Barry's Conjecture 10 on the inverse Rueppel Hankel transform

## Problem

Conjecture 10 asserts that the Hankel transform for the generating function
$g(X)=1-X/r(X^2)$ is periodic with repeating block $1,-1,-1,0$.
Here $r(X)=\sum_{k\ge 0} X^{2^k-1}$ is the Rueppel series from Section 1.
For each $n\ge 0$, take the determinant of the integer matrix with
entry $[X^{i+j}]g(X)$ for $0\le i,j\le n$. The four values for
$n\equiv 0,1,2,3\pmod 4$ are respectively $1,-1,-1,0$.
[Barry v2, Section 3, p. 7](https://arxiv.org/pdf/2107.00442v2#page=7)

## Motivation

Example 9 gives an initial periodic segment. The conjecture asks for the
signs and zeros at every size. The signs distinguish two residue classes
from the class with value one over the integers.

## Gap

Cigler's Theorems 1.1 and 2.1 give integer signs at shifts zero and one.
Section 3.2, equation (3.6) and the formula following it on pp. 19–20,
give $d(2k,2)=(-1)^k$ and $d(2k+1,2)=0$ for $k\ge 0$, with
$d(m,2)=\det(a_{i+j+2})_{0\le i,j<m}$ and $d(0,2)=1$.
The square of this evaluation is the shift-two denominator control.
The repository's Sun A006077 binary determinants evaluate shifts zero
and one in characteristic two. The inverse and substitution in Barry's
generating function require further determinant identities.
[Cigler v2, §3.2](https://arxiv.org/pdf/1803.05164v2#page=19) ·
[Sun binary formalization](../D5/S3/Combinatorics/Hankel/SunA006077Binary.lean)

The bounded screen attached to #43278 identified work on Barry's 2020
precursor and related Rueppel transforms. Within that screen the exact
Conjecture 10 settlement remained unlocated. [Issue #43278](https://github.com/the-omega-institute/trureturing/issues/43278)

## Route

Let $b=1/r$, and write $H_m^{(s)}(u)$ for the size-$m$ Hankel matrix of
coefficients of $u$ shifted by $s$. If $T_m$ is the lower unit triangular
Toeplitz matrix of $r$, coefficient convolution in $rb=1$ gives
$T_mH_m^{(1)}(b)T_m^{\mathsf T}=-H_m^{(1)}(r)$ and
$T_{m+1}H_{m+1}^{(0)}(b)T_{m+1}^{\mathsf T}=1\oplus(-H_m^{(2)}(r))$.
Both identities include $m=0$. Taking determinants supplies the sign
$(-1)^m$ in each identity.

Parity reordering shows that the squared determinants of $r$ at shifts zero
and one are one for every size, by simultaneous induction. At shift two
the squared determinant is one for even size and zero for odd size.
The target series is one at index zero, zero at positive even indices,
and $-b_j$ at index $2j+1$. A final parity reordering gives
$h_{2k}=(-1)^k$ and gives $h_{2k+1}=-1$ for even $k$ and zero for odd $k$.
The reciprocal congruences require only a commutative ring and a normalized
unit series. The Rueppel support enters in the parity induction.

## Falsifier

A natural $n$ at which the size-$(n+1)$ determinant over the integers differs
from the designated residue value would refute the conjecture.

## Evidence

The Lean theorem `D5.S3.Combinatorics.Hankel.BarryConjecture10.barry_conjecture_10`
has one input $n$ and states the determinant equality with the expanded
power-series expression. The only other authored public declaration is the source series `rueppel`.
The theorem uses `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../D5/S3/Combinatorics/Hankel/BarryConjecture10.lean)

## Triage

First-tier named open problem from Barry v2, Section 3. The scratch Lean
proof resolves the printed claim for all natural indices. Admission basis
is `open-problem-resolution` under issue #43278. The proof is content,
using the finite reciprocal congruences and parity induction. The block determinant uses the frozen `SunA006077.cross_block_det`
from `SunA006077Blocks`, including its specialization $A=0$, $B=C=I$
for the swap. Both parity reindexings use the owner definitions
`SunA006077.parityEquiv` and `SunA006077.oddEquiv` in `SunA006077Binary`.
The symbolic all-index proof has `utility: none`. The admission basis is the whole conjecture
resolution, with no separate escape-witness claim.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/43278)

## ASSUMED-UNVERIFIED

Publication priority and exhaustive literature coverage remain unverified
outside the bounded screen for #43278.
