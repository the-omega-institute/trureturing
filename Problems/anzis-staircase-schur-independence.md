---
slug: anzis-staircase-schur-independence
bibkey: anzis2016jacobitrudi
doi: 10.48550/arXiv.1611.00216
url: https://arxiv.org/pdf/1611.00216v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hankel/SunA006077Blocks.block_zero
---

# Anzis et al. Conjecture 8.7 on staircase Schur vanishing

## Problem

Conjecture 8.7 says “The families {sδₖ | k odd} and {sδₖ | k even} are set-wise independent.”
Section 8 concerns vanishing under specialization to a finite field. The partition is
δₖ = (k, k−1, …, 1). [Anzis, Chen, Gao, Kim, Li, and Patrias, arXiv:1611.00216v1, p. 32](https://arxiv.org/pdf/1611.00216v1#page=32)

Let $F$ be a finite field of size $q$, let $N\ge 1$, and let
$Z\subseteq S\subseteq\{1,\dots,N\}$ with all elements of $S$ of one parity.
Choose the single shared tuple $h=(h_1,\dots,h_{2N-1})\in F^{2N-1}$.
Set $h_0=1$ and $h_j=0$ for $j<0$. Jacobi–Trudi gives
$J_k(h)=\det[h_{k+1-2i+j}]_{1\le i,j\le k}$. The exact pattern count is
$$
\#\{h\in F^{2N-1}:\ \forall k\in S,\ J_k(h)=0\iff k\in Z\}
= q^{2N-1-|S|}(q-1)^{|S|-|Z|}.
$$

## Motivation

Dividing the count by $q^{2N-1}$ gives the joint probability
$(1/q)^{|Z|}(1-1/q)^{|S|-|Z|}$. Any finite selection of a parity family
lies in a common prefix of staircase sizes. The largest positive coefficient
index in $J_k$ is $2k-1$. Hence one tuple suffices, including its unused entries. The ordinary and shifted Hankel blocks also occur
in the residue decomposition for Sun’s sequence. [Sun Hankel blocks](../Blueprint/D5/S3/Combinatorics/Hankel/SunA006077Blocks.md)

## Gap

The source gives the marginal in Theorem 6.5 and neighboring same-parity pairs
in Corollary 8.5. The literature checked for the preregistration contains the
two main determinant tools below. The bounded screen found no prior publication
explicitly settling the staircase conjecture. [Preregistration #37295](https://github.com/the-omega-institute/trureturing/issues/37295)

## Route

Transpose after reversing both axes to obtain the Hurwitz entries $h_{2j-i}$.
Write $A(z)=1+h_2z+h_4z^2+\cdots$, $B(z)=h_1+h_3z+h_5z^2+\cdots$ and
$\rho_j=[z^j]B/A$. The truncated convolution $B=A\rho$ has unit diagonal
in the odd coordinates and induces a finite bijection. After factoring the
unit upper triangular Toeplitz matrix for $A$, the odd-indexed rows in
zero-based numbering become coordinate vectors. Moving those rows first
and reversing the remaining rows leaves a Hankel block with shift zero at
odd staircase sizes and shift one at even sizes. The determinant signs
are units in every characteristic. [Barry, Proposition 1](../Library/LinearAlgebra/barry2012hurwitz.md)

For leading Hankel determinants $D_j=\det[x_{i+\ell}]_{0\le i,\ell<j}$,
let $r<n$ be the last nonsingular order in the prescribed prior pattern,
with $D_0=1$. Solve the leading system for $c\in F^r$ and form
$d_j=x_{r+j}-\sum_{\ell<r}c_\ell x_{j+\ell}$. The solve sets $d_j=0$ for
$j<r$. Unit lower triangular row elimination reduces a run after $r$ to
successive residual zeros. When all earlier residuals through $d_{n-2}$
vanish, $D_n$ vanishes exactly when $d_{n-1}=0$. The empty solve at $r=0$
gives the same result with $d_j=x_j$. [García-Armas, Ghorpade, and Ram, §5](../Library/LinearAlgebra/garciaarmas2011hankel.md)

Every prior status is determined below $t=r+n-1$, including the singular
orders whose matrices may themselves contain $x_t$. The earlier determinants
through $r$ and the recurrence solve stay fixed. The later prior statuses are
fixed by residual equations through $d_{n-2}$. Thus varying $x_t$ gives
exactly one zero value and $q-1$ nonzero values for $D_n$ on every qualifying
fiber. Counting and then summing over unspecified statuses gives the arbitrary
selection result. The even coefficients and any skipped moment coordinate
are unrestricted factors.

## Falsifier

A finite field and a single tuple space for which a same-parity pattern has a
different count would refute the formula. The theorem includes the empty
selection, $N=1$, and all characteristic-two finite fields.

## Evidence

The native Lean theorem is
`D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.joint_pattern_card`.
The Lean determinant has zero-based entry $h_{k-2i+j}$. The coefficient
function uses zero beyond the sampled range, which lies above every index
used by an admitted determinant. The parity and range hypotheses constrain
only the selected indices. The two exponents count free coordinates and
selected nonzero events, respectively.

For the printed discrepancy, row reversal of the Jacobi–Trudi matrix for
$(m^m)$ gives the leading Hankel matrix on $h_1,h_2,\dots$ up to sign.
For orders two and three the common sample is $F^5$. The Hankel count gives
$q^3$ simultaneous zeros and marginal counts $q^4$. In particular over
$\mathbf F_2$ there are $8$ simultaneous zeros among $32$ tuples, so the
joint probability is $1/4$. This corroborates Proposition 8.1 for these
squares and conflicts with Remark 8.3 on p. 31. [Pinned source](https://arxiv.org/pdf/1611.00216v1#page=31)

## Triage

### What the settlement shows

The quotient bijection turns each parity family into one sequence of leading
Hankel determinants. The affine fiber argument gives the full joint law
and hence the original vanishing independence claim and its neighboring
same-parity cases. The argument also gives the corresponding leading Hankel
law on a shared moment tuple.

## ASSUMED-UNVERIFIED

The literature screen leaves priority beyond the inspected works open.
