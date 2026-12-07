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

## Weight 24 through the remaining critical indices

The Euler logarithms of the two normalized Hecke eigenforms on
\(S_{24}\) give a stronger conductor-uniform pair criterion. At
every complex \(s\) with \(\operatorname{Re}s\geq13\),
\[
|\chi_1(2)-\chi_2(2)|\geq 8/5
\]
implies independence of the two twisted L-functionals.
In the logarithm of the eigenform ratio, isolate the linear
term at 2. Exact coefficient bounds through prime 500 and
the Euler-product and prime-power tails give
\(0.21\) for the higher powers at 2 and \(1.5\) for the
odd-prime contributions to the difference of two logarithms.
The leading term at the boundary exceeds \(1.7796875\).
Both the strict lower bound and the exclusion of nonzero
multiples of \(2\pi i\) survive throughout the half-plane.
The primitive functional equation then covers every allowed
weight-24 critical index in Conjectures 6.3 and 6.4.

For primitive characters of the same parity at common odd
conductor, the sufficient criterion can be weakened to the
condition that the order of \(\chi_1(2)/\chi_2(2)\) lies outside
\(\{1,4,6\}\). The Fukuhara–Yang formula for twisted period
polynomials, applied to the explicit ordinary-period kernel
bases of \(S_{24}\), gives simultaneous character Galois
equivariance of the rank test. The Gauss sums enter as nonzero
column factors. A suitable primitive power of the ratio
has distance at least \(8/5\) from 1.

Consequently both conjectures at weight 24 hold for all their
allowed critical indices and character tuples at every conductor
\(D=p^a\), \(a\geq1\), for \(p\in\{3,5,7,11\}\).
More generally it suffices that the group of units modulo odd
\(D\) be generated by \(2,-1\) and neither 4 nor 6 divide
\(\varphi(D)/2\). This also yields the full mixed-conductor
family \(D=11^a47^b\), \(a,b\geq1\), by coprime orders,
lifting of multiplicative orders, and the Chinese remainder
theorem. This argument proves all permitted tuple sizes
at these conductors, including nonsquarefree ones.
The general every-tuple assertions remain open.

[Fukuhara–Yang](https://arxiv.org/html/0903.4785v1#ThmTheorem1)
· [Uniform proof, exact bounds and conductor consequences](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7369608016)

## Ramified-prime improvement and exceptional ratio orders

At an odd common conductor divisible by 3, primitive characters
whose ratio at 2 has order four give independent twisted periods
in every permitted weight-24 index. If the conductor is divisible
by 15, the conclusion holds for every pair with distinct values
at 2, including ratio order six.
The improvement comes from removing the primes dividing the
conductor from the Euler logarithm before bounding its tail.
Exact Hecke coefficient estimates at the omitted primes supply
the margin for the smaller character separation. The same
functional equation and simultaneous Galois rank transfer
apply to all critical indices.

For every \(a,b\geq1\), both Ni–Xue conjectures at weight 24
hold for all permitted character tuples at conductor
\(D=3^a5^b\). The group of units modulo \(D\) is generated by
\(2,-1\), so distinct same-parity characters necessarily have
distinct values at 2. This family includes primitive pairs
of both exceptional ratio orders four and six, with explicit
examples for every \(a\geq2,b\geq1\).
The case of characters agreeing at 2 and the unrestricted
conductor conjectures remain open.
[Exact estimates and complete conductor-family proof](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7370248563)

## Complete two-power conductor family at weight 24

For every \(a\geq1\), both Ni–Xue conjectures at weight 24
hold at common conductor \(2^a\) for every allowed critical
index and every permitted primitive-character tuple.
The singletons follow from absolute Euler-product convergence
at the reflected critical integer. For distinct primitive
same-parity pairs, the character values at 2 both vanish,
so the earlier separation argument does not apply.

Arithmetic rank transfer makes a hypothetical dependent pair
remain dependent under simultaneous character Galois powers.
The Euler logarithms then agree, with the logarithm branch
controlled by exact tail bounds. The odd-frequency Fourier
projection on the cyclic character power group eliminates
all even prime powers. A unique largest odd coefficient is
the one containing the prime 3, so any multiplicative
symmetry would have to fix that coefficient and hence the
character itself. One residue estimate modulo 32 gives the
uniform dominance for every \(a\geq6\); two explicit finite
Fourier identities cover the initial nonvacuous exponents.
No lower bound on character separation is required. The
general mixed even-conductor and unrestricted-conductor
assertions remain open.

[Complete proof and exact Fourier coefficient bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7372666293)

## Mixed even conductors with unbounded exponents

For every \(a\geq7\) and \(b\geq1\), both Ni–Xue conjectures
at weight 24 hold at conductor \(2^a3^b\) for every permitted
critical index, parity, and primitive-character tuple.
Both 2 and 3 are ramified. Simultaneous Galois powers act
independently on the 2-primary and 3-primary character
coordinates by the Chinese remainder theorem.
A partial odd-frequency Fourier projection on the 2-primary
coordinate has a unique dominant coefficient containing
prime 5, uniformly over the unprojected 3-primary variable.
The coefficient fixes the first power coordinate; variation
in the second Galois coordinate fixes the second power.
The remaining possible quadratic ratio \(\chi_{24}\) is
invisible at \(-1\) and 5, but its coefficient at 13
excludes it. The bound is uniform by an exact fixed
modulus-64 residue estimate. The mixed family with smaller
2-primary exponent remains to be settled.
[Full proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7373409152)

The remaining exponents in this mixed family also satisfy
both conjectures at weight 24. For \(b\geq6\), project on the
wild 3-primary coordinate and use the fixed modulus-243
coefficient bound to force agreement at 5. The remaining
ratio is detected at 13. Exact finite Fourier coefficient
identities handle \(2\leq a\leq6,\ 1\leq b\leq5\).
Together with the previous large-\(a\) theorem, this proves
the full two-parameter family \(2^a3^b\) for all \(a\geq2\),
\(b\geq1\), with every original index, parity and character
tuple. The case \(a=1\) is vacuous for primitive characters.
[Completion proof and independently checked coefficient bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7374962224)

## Joint Fourier rigidity with arbitrary odd conductor factors

Write a common primitive conductor as \(D=2^aC\), with \(C\) odd,
and decompose each character into its two CRT factors
\(\chi_i=\lambda_i\theta_i\). Set
\(t=\max(1,v_2(\operatorname{ord}\theta_1),v_2(\operatorname{ord}\theta_2))\).
At weight 24, if \(a\geq t+8\) and two primitive same-parity characters
have different values at one of \(3,5,7\), then both Ni–Xue conjectures
hold for the pair at every allowed critical index. The proof compares
partial Fourier coefficient arrays directly under simultaneous Galois
powers, including unequal orders of the odd character factors. Exact
residue estimates give sequential recovery of the values at 3, 5 and 7.

All allowed tuples satisfy both conjectures at conductors \(2^a5^b\)
for \(a\geq8\), \(2^a11^b\) for \(a\geq9\), and \(2^a17^b\) for
\(a\geq12\), with \(b\geq1\) throughout. Generation of the local unit
groups with the recovered prime values proves these unbounded families.
A finite rational Ramanujan-trace criterion also applies to arbitrary
common conductors and unequal full character orders. The unrestricted
conjectures remain open.
[Complete proof and independent arithmetic review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7377390423)

## Complementary odd-primary projection

Both weight-24 conjectures hold for all permitted tuples and indices
at every conductor \(2^a5^b\), \(a\ge2,b\ge1\), and at every
\(2^ap^b\), \(a\ge2,b\ge3\), for \(p=11,17\).
The wild-prime Fourier projection retains the common complementary
Galois variable and includes the negative Ramanujan siblings.
Exact residue estimates and phase recovery treat unequal orders.
The bounded base identities complete the entire mixed 2–5 family.

For an odd prime \(p\) and \(D=p^b C\), with \(C\) even and coprime
to \(p\), let \(t\) be the maximum \(p\)-primary order exponent
of the two complementary local characters. If
\(p^{b-\max(1,t)}>(500p)^{p-1}\), any dependent pair agrees at
each unramified prime among 3, 5 and 7. The resulting criterion also
applies to arbitrary even complementary conductors.
The unrestricted conjectures remain open.
[Proof and independent exact arithmetic review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7378932034)

## Completion of the mixed 2–11 and 2–17 families

Both original conjectures at weight 24 now hold for every allowed
tuple and critical index at every conductor \(2^a11^b\) or
\(2^a17^b\) with \(a\geq2,b\geq1\). The remaining bounded rectangles
are settled by signed tensor Ramanujan Fourier arrays, interval
anchor matching, exact congruence reindexing and complete progression
and prime-power tails.

For arbitrary odd complementary conductor \(C\), the general
\(2^a C\) recovery criterion improves to \(a\geq t+6\) for
agreement at every unramified member of \(\{3,7\}\) in a dependent
pair, where \(t\) is as above. Even-frequency projection removes the
odd powers at 5. This also proves the full mixed family \(2^a13^b\)
for \(a\geq8,b\geq1\). The unrestricted conjectures remain open.
[Exact proofs and independent arithmetic review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7379956855)

## Simultaneous recovery for three-prime conductors

Both weight-24 conjectures hold for every permitted tuple at
\(D=2^a3^b5^c\), \(a\geq2,b,c\geq1\), whenever \(b\geq6\),
\(c\geq5\), or \(b\geq3,c\geq4\). Joint wild-3 and wild-5
Fourier projections keep the complete Ramanujan siblings and
complementary Galois variable. The exact bounds at 7, 13 and 11
recover full character values. The units are generated by
\(-1,7,11,13\) at these conductors. More general even complements
are covered under the local-order and generation conditions
in the proof. The remaining small exponent region and unrestricted
conjectures are open.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7380958730)

## Complete conductors supported on 2, 3 and 5

At weight 24, both original Ni–Xue conjectures hold for every primitive-character tuple and allowed index and parity at conductor \(2^a3^b5^c\), \(a\ge2,b,c\ge1\). The earlier proper-support results give the same conclusion for every conductor whose prime factors are contained in \(\{2,3,5\}\). For \(a\ge9\), complementary-order Fourier comparisons recover the values at 7, then 13, then 11, uniformly in both odd exponents. The partial multiplier congruence obtained at 7 is strengthened at 13 before recovery at 11. The 119 remaining exponent triples are covered by exact outward-rounded tensor Fourier intervals and eight split-Mellin determinant bounds at conductors 180, 240 and 480. Independent review reproduced all three arithmetic certificates and the full 119-triple run. The arbitrary-prime-support conjectures remain open.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7382388175)
· [Executable exact arithmetic certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7382389056)

## Complete mixed 2–7 and 2–13 conductors

Both original weight-24 conjectures hold at every conductor \(2^a7^b\) or \(2^a13^b\), \(a\ge2,b\ge1\), for all permitted indices, parities and tuples. A prime-square domination lemma retains the actual Ramanujan sibling weights and recovers the full unramified pivot values at arbitrarily large odd-primary order. Independent exact arithmetic reproduction covers the remaining 26 conductors, with zero unresolved comparisons in 52 parity cases. The mixed result leaves pure powers of 13 outside its scope, and arbitrary-prime-support conjectures remain open.
[Complete proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7383476086)
· [Executable certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7383477307)

## Complete pure powers of 13, 17 and 41

Both weight-24 conjectures hold for every conductor \(p^b\), \(p\in\{13,17,41\}\), \(b\ge1\). The first unramified prime 2 recovers the wild exponent and tame value by exact Fourier maximality and phase comparison, using the full prime-order Ramanujan kernel at \(b=2\) and its prime-square majorant at larger exponents. At 17 and 41 a second pivot 3 completes generation. Rigorous root-of-unity intervals certify the remaining prime conductors. Independent review reproduced the arithmetic and coefficient input.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7384625201)
· [Executable certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7384626185)

## Fermat-quotient recovery and pure 61- and 181-power families

For an odd conductor \(p^b C\), \(p\ge23,b\ge2\), with prime-to-p complementary character orders, ten fixed Fermat-quotient noncollisions give recovery of the exact wild exponent and full value at 2. The proof uses global absolute Euler-log mass and the negative Ramanujan sibling weights, uniformly in the exponent. Generation by 2 and −1 yields independence. Both original conjectures at weight 24 consequently hold for all \(61^b\) and \(181^b\), with their prime bases verified by exact root-interval arithmetic.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7384911987)
· [Executable certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7384913186)

## Strengthened one-condition recovery and pure 37-power conductors

Both original weight-24 conjectures hold at every \(37^b\), \(b\ge1\). More generally at odd conductors \(p^bC\), \(p\ge7,b\ge2\), with prime-to-p complementary character orders and a nonzero Fermat quotient at 2, it suffices that 3 ramify or have Fermat quotient distinct from that at 2. The previous exceptional-order separation fixes the wild multiplier before Fourier projection. A three-term mass estimate recovers full value at 2. Generation by 2 and −1 yields independence. This strengthens the preceding ten-term criterion; the prime base at 37 has exact interval certification.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7385239034)
· [Executable certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7385242455)

## Uniform odd-conductor separation when 3 ramifies

The weight-24 odd-prime absolute Euler-log norm is strictly less than \(721498187/10^9<0.722\). The exact first coefficients of \(\Delta^2\) through 4000, retained higher coefficients to 500 and rigorously bounded infinite tails give the estimate. It implies order-independent separation for primitive same-parity pairs at any odd conductor divisible by 3 with unequal values at 2. Generation by 2 and −1 gives both original conjectures for every permitted tuple. In particular the full families \(3^a p^b\), \(a,b\ge1\), for \(p=29,53,101,149,173,197\) follow from the checked local orders.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7385819774)
· [Executable exact bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7385820722)

## Complete mixed 5–7 and 5–19 conductors

Both original weight-24 conjectures hold at every \(5^a7^b\) and \(5^a19^b\), \(a,b\ge1\). The local orders imply generation by 2 and −1. A hypothetical ratio of order six has a nontrivial cubic phase at 3 from the second prime and the negative quadratic sign from 5, giving distance one at 3. The improved odd-prime absolute norm then gives strict separation for both exceptional orders.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7386224221)

## Equal-at-three and order-four phase criteria

At weight 24 and odd common conductor, distinct values at 2 and equal values at 3 suffice for both original independence conjectures at every permitted index. For ratio order four at 2, the same conclusion follows if the ratio at 3 has order dividing four and is different from −1, or if 3 ramifies. The refined Euler-log estimates and simultaneous cyclotomic unit powers prove these statements. In particular all prime powers \(p^b\), \(b\ge1\), for \(p=613,661,757,853\) satisfy both conjectures, by tame-quotient generation and multiplicative-order lifting. The unrestricted conductor assertions remain open.
[Complete proof, exact arithmetic and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7386342589)

## Uniform order-four separation and distinct values at 2

At odd common conductor, every primitive same-parity pair whose ratio at 2 has order outside \(\{1,6\}\) satisfies both weight-24 conjectures at all original indices. For order four, the squared norm of the leading difference on the simultaneous cyclotomic-unit orbit is two. Each root-power function has inner product of absolute value at most one with that difference, by multiplicativity of the normalized Ramanujan sum and the fourth-root shift of its 2-primary factor. The nonleading positive log norm is smaller than the leading coefficient. This removes all additional conditions at 3 for order four.

Every pair differing at 2 also satisfies both conjectures at reflected critical arguments \(s\ge14\), by separately scaling the higher-2 and odd-prime log budgets. The only remaining ratio order for distinct-at-2 pairs is six at \(s=13\), beyond the proven special cases. A sufficient whole-conductor condition is generation by 2 and −1 with \(6\nmid\varphi(D)/2\).
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7386786141)

## Uniform order-six phase resonance

For a primitive same-parity pair at odd common conductor, suppose the ratio \(a/b\) of its values at 2 has order six and put \(\alpha=a^2/b\). Dependence at either original boundary entry reflecting to \(s=13\) forces an unramified prime \(p\in\{3,5,7\}\) where \(\chi_1(p)=\alpha\) or \(\chi_2(p)=-\alpha\). Its local ratio order must belong to \(\{2,3,5,7,11,13,17,19,23,30,42,66\}\). If neither \(a\) nor \(b\) is −1, only orders 2, 3 and 5 remain. If either is 1, the exact ordered phase pair must be \((\alpha,-\alpha)\). The compatible higher powers of the values at 2 sharpen the Galois correlation bound, with all infinite Euler-log tails retained. Absence of resonance proves independence at every original permitted index. The unrestricted boundary case remains open.
[Full proof and independent exact verification](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7389314310)

## Wild-order obstruction and complete mixed 13–23 conductors

For primitive same-parity characters at an odd common conductor \(D=p^eC\), where \(p\ge5\) is prime and \((p,C)=1\), let \(t\) be the maximum complementary \(p\)-primary character-order exponent. If the ratio of the two values at 2 has order six and
\[
e>t+v_p(r^{p-1}-2^{p-1})
\]
for every unramified \(r\in\{3,5,7\}\), the preceding phase-resonance condition is impossible. Faithfulness of the primitive wild character component gives this local-order obstruction with arbitrary complementary conductor. It suffices to replace \(t\) by \(v_p(\lambda(C))\), which is zero for the largest prime divisor of \(D\).

Both original weight-24 conjectures hold for every conductor \(13^a23^b\), \(a,b\ge1\), across all allowed indices, parities and primitive tuples. The values at 2 and at −1 distinguish all characters. The wild-order criterion handles \(a\ge2\), and the full 23-primary Ramanujan average handles \(a=1,b\ge2\), including the infinite higher-power tail. Four exact Euler-log intervals at conductor 299 finish the base case. Independent review verified the arithmetic, and a standalone integer q-expansion certificate reproduces the strict uniform margin. Arbitrary-prime-support conjectures remain open.
[Proof, independent review and executable certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1229#issuecomment-7396597059)
