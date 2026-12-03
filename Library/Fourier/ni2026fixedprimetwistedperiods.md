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

## Fixed-weight density at a common conductor

Fix even weight \(K\), write \(d=\dim S_K\), and fix a parity and
\(1\le n\le d\). As the common conductor \(D\) tends to infinity,
a proportion \(1-o(1)\) of ordered distinct primitive character
\(n\)-tuples gives independent periods simultaneously at all
noncentral critical integers. This holds when \(\gcd(D,d!)=1\)
or when the number of distinct prime factors of \(D\) is bounded.
Also the proportion of twists vanishing on any nonzero form tends
to zero uniformly over the form at each such integer.

Primitive character orthogonality and parity projection give independent
Haar prime phases along subsequences with a fixed limiting profile of
prime divisibility. The triangular coefficient basis, or strong
multiplicity one away from the finitely many excluded primes, supplies
a nonzero Fourier coefficient of the exact random determinant.
An analytic Fourier series on the product torus with a nonzero
coefficient has a Haar-null zero set. Absolute tails and the primitive
twist functional equation transfer the density statement to the
critical integers. The dimension-only conjectures concern every tuple.
[Common-prime proof](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7363663049)
[Composite-conductor proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7363756690)

## Pairs at arbitrary common primitive conductors

Fix an even weight with at least two normalized Hecke eigenforms.
At any admissible common conductor tending to infinity, a proportion
\(1-o(1)\) of ordered distinct pairs of primitive characters of a fixed
parity gives independent twisted periods at all noncentral critical
integers. Independence holds already on the span of any chosen two
distinct eigenforms. On that span, the proportion of vanishing twists
tends to zero uniformly over nonzero forms.

The variance of the Euler logarithm of the ratio of two twisted
eigenform values can tend to zero. Rankin–Selberg prime orthogonality
bounds its decay by a power of the logarithm of the conductor.
Quantitative primitive character orthogonality then compares the moments
of the normalized ratio logarithm with the independent Haar model.
Each subsequential limit is non-atomic by a surviving prime term or the
Lindeberg theorem. The primitive functional equation transfers the result
to the lower critical integers.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7364743325)

## Full tuple sizes in two additional conductor ranges

The fixed-weight density-one conclusion and uniform zero count also
hold in each of the following ranges, for every tuple size up to the
cusp-space dimension.

- The conductor \(D\) is divisible by every prime up to
  \(\sqrt{\log D}\). The Rankin–Selberg prime number theorem supplies a
  uniform covariance lower bound from the available primes in an
  interval of size proportional to \(\log D\). At that variance scale
  the composite-index tail tends to zero, leaving a non-atomic limit
  for the normalized prime sum.
- The least bound \(P_K(D)\) for a set of primes outside \(D\) whose
  Hecke eigenvalues distinguish every pair of eigenforms satisfies
  \(\log P_K(D)=o(\log\log D)\). Hecke products of degree at most
  \(d-1\) give a Fourier coefficient witness for every nonzero cusp
  form. A logarithmic small-value estimate and Bernstein polynomial
  comparison transfer the Haar bound to the growing character modulus.

Both ranges allow an unbounded number of distinct prime divisors.
The density theorem below removes the conductor conditions.
[Proofs and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7364860428)

## Fixed-weight density at arbitrary common conductors

Fix even weight \(K\), a parity, and a tuple size at most
\(\dim S_K\). As the common conductor tends to infinity through
admissible primitive conductors, a proportion \(1-o(1)\) of ordered
distinct primitive-character tuples gives independent twisted periods
simultaneously at every noncentral critical integer. The proportion
of twists vanishing on a nonzero form tends to zero uniformly over
the form. There is no condition on the factorization of the conductor.

Polarized Cayley–Hamilton and the prime-power Hecke recurrence control
the tails in total prime multiplicity relative to the Haar variance.
Carbery–Wright and Jensen's inequality give a uniform small-value bound
on the normalized Haar model. Quantitative primitive-character
orthogonality supplies an exactly finitely independent phase model
after smoothing and a vanishing correction in total variation.
Introducing independent radii and applying Kane's Gaussian polynomial
threshold theorem transfers the small-value estimate to the exact
twist ensemble. The primitive functional equation supplies the
lower critical integers. The every-tuple conjectures remain open.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7365304566)

## Exact weight-24 independence for separated character values

On \(S_{24}\), the twisted L-functionals for any two Dirichlet
characters satisfying
\[
|\chi_1(2)-\chi_2(2)|\ge\sqrt{3}
\]
are independent at every complex argument with real part at
least 15. The normalized eigenvalue gap at 2 has square
\(1297521/131072\), obtained from the Hecke matrix in the basis
\(\Delta E_4^3,\Delta^2\). The Cauchy–Binet expansion of the determinant
has a leading term at the pair of indices 1 and 2. The absolute
divisor-sum estimate makes the ratio of the remaining terms to
that term strictly smaller than one, uniformly for all conductors.

For primitive same-parity characters of common conductor this
proves Conjecture 6.3 at \(3\le\ell\le9\) and Conjecture 6.4 at
\(3\le\ell\le8\) under the original parity requirement and the
displayed separation. In particular the pair of primitive quartic
characters at every prime congruent to 5 modulo 8 satisfies the
criterion. The argument sharpens Ni's leading-term method at this
fixed weight.
[Ni, Section 7](https://arxiv.org/html/2610.11974v1#S7)
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7366244374)
