---
bibkey: ni2026fixedprimetwistedperiods
authors: Tianyu Ni
year: 2026
title: Rational spanning sets of level-one cusp forms from Eisenstein series at prime levels
doi: 10.48550/arXiv.2608.04241
url: https://arxiv.org/abs/2608.04241v1
claim: Question 3 asks for an effective large-weight threshold for independence of fixed-index periods twisted by a prescribed tuple of quadratic characters.
strata_touched: []
license: citation-only
triage: anchor
---

# Fixed-tuple twisted periods of level-one cusp forms

Question 3 fixes an integer \(t\ge0\) and distinct primes
\(p_1<\cdots<p_r\) in a single odd residue class modulo \(4\). It asks for an effective \(Y\)
such that the periods \(r_{t,\chi_{p_j}}\) are linearly independent on
\(S_K(\mathrm{SL}_2(\mathbb Z))\) for every even \(K>\max(Y,2t+2)\).
[Ni, Question 3 and formula (5.1)](https://arxiv.org/html/2608.04241v1#ThmQuestion3)

Put \(H=\prod_j p_j\), \(P=p_r\), and
\(M=\lceil 6rP(1+2\log P)\rceil\). The proof gives independence for every even
\[
K\ge\max\{4(t+1),40\min(H,M)\}.
\]
It also allows mixed parity of the Legendre characters and covers \(t=0,1\).
The classical Poincaré coefficient formula and the Bessel integral bounds
make \(m^{K-t-1}L(P_{K,m},\chi,K-t-1)\) uniformly close to \(\chi(m)\).
A complete unit character table at modulus \(H\) supplies one full-rank
matrix. The first \(M\) consecutive rows supply another, since primitive
quadratic Gauss expansions control each off-diagonal Gram entry. The
functional equation transfers the independence to the prescribed argument.

The full unit-table argument applies to any family of distinct primitive
characters with conductors dividing \(H\) at each real \(u\ge1\) and even
\(K\ge\max(4u,40H)\).
[Proof, source checks, and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229)

## Common-conductor range

For a common conductor \(D\), the Jackson–Knightly first moment gives
independence for all primitive characters at real \(3\le u\le K/2-1\)
when \(K\ge40D^2\) is even. This covers the corresponding weight range
of Ni–Xue's Conjectures 6.3 and 6.4. A second estimate gives independence
at even \(K\ge40D\) when \(u\ge1\), \(K/2-u\ge2\), and
\(K/2-u\ge 1/2+\log_4(36\pi D)\). Summing the Poincaré Fourier
errors in each unit residue class bounds the full perturbation by one
half in the maximum row-sum norm. The dimension-only conjectures
remain open. For fixed weight, infinitely many prime conductors make
the two first-moment main terms have rank at most two on the initial
Poincaré tests for a suitable triple of even characters.
[Proofs and the rank obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7340107864)

Ni's October sequel gives density-one tuples at a fixed weight. Wang
varies the real evaluation argument. Hui Xue lists an unavailable
manuscript titled *Linear independence of L-functionals*, leaving
first-publication priority unresolved.
[Ni, Corollary 6.1 and Remark 6.2](https://arxiv.org/html/2610.11974v1)
· [Wang](https://arxiv.org/abs/2611.02933)
