---
bibkey: gagatsos2026wignerhusimi
authors: Christos N. Gagatsos
year: 2026
title: "Wigner negativity costs phase-space area: A conjectured refinement of the Lieb–Solovej inequality at Rényi order one half"
doi: null
url: https://arxiv.org/abs/2611.30969v1
claim: Section II Conjecture 1 bounds the Wigner absolute mass by the squared integral of the Husimi amplitude divided by 8π.
strata_touched: []
license: citation-only
triage: anchor
---

# Sharp Wigner–Husimi bounds for two families of pure states

For a single-mode state let \(N=\int |W|\) and
\(A=(\int\sqrt Q)^2/(8\pi)\), in the physical quadrature
normalization of Gagatsos. Conjecture 1 asserts \(N\le A\),
with equality precisely for coherent states on the
finite-functional domain. Proposition 2 gives \(N\le2A\).
The following two families satisfy the conjectured coefficient.
[Conjecture 1 and Proposition 2](https://arxiv.org/abs/2611.30969v1)

For a finite or countable coherent superposition
\(\Psi=\sum_j c_j|r_j\rangle\) with summable coefficients, put
\(S=\sum_j|c_j|\), \(T=\sum_j|c_j|^2\), and \(Z=\|\Psi\|^2\).
If at least two coefficients are nonzero and the centres are
pairwise separated by \(d\ge4\sqrt{\log(24/(1-T/S^2))}\),
then \(Z>0\) and the normalized state satisfies
\[
 A-N\ge\frac{S^2-T}{6Z}>0.
\]
Voronoi cells give the lower bound
\(A\ge S^2(1-2e^{-d^2/16})^2/Z\) by accounting for the
Gaussian amplitude lost in other cells. For each conjugate
pair of Wigner cross terms, the cosine has frequency
\(|r_i-r_j|\). Gaussian integration of its absolute-value
Fourier series bounds its contribution by
\((2/\pi)(1+e^{-d^2})\) times the pair's coefficient mass.
The two estimates give the stated strict margin. Absolute
summation in Hilbert norm and in the two \(L^1\) expansions
allows countably many packets.

When all unordered midpoints, including diagonal midpoints,
are distinct, dilating all centres by \(R\to\infty\) gives
\(A\to S^2/T\) and \(N\to1+(2/\pi)(S^2-T)/T\).
For finitely many packets the Gaussian envelopes separate and
each fringe has average \(2/\pi\). The uniformly summable
tails pass these limits to the countable case.

For every fixed Fock cutoff \(n\), every normalized pure state
in the span of levels \(0,\ldots,n\) sufficiently near the
vacuum in phase distance \(\varepsilon>0\) satisfies \(N<A\).
Displacements give the corresponding result around any
coherent state in its displaced cutoff. Quantitative
generalized Wehrl stability bounds \(A-1\) below by a constant
times the squared distance to the coherent orbit. In this
cutoff that distance is at least a positive multiple of
\(\varepsilon^{2n+2}\), using the Poisson tail of coherent
states and the triangle inequality for small displacements.
The Wigner function is a Gaussian times a polynomial whose
coefficients differ from the vacuum coefficients by
\(O_n(\varepsilon)\). Its negative part is supported outside
radius of order \(\varepsilon^{-1/(2n)}\), so \(N-1\) decays
faster than every power of \(\varepsilon\). This includes
perturbations tangent to the coherent orbit.
[Frank–Nicola–Tilli, Theorem 3](https://arxiv.org/abs/2307.14089v3)

The general sharp inequality remains open in the literature
checked.
[Complete proofs and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176)

## Uniform bounds for coalescing centres and two Fock levels

There is an absolute \(d_*>0\) such that every superposition
with two nonzero coefficients and distinct coherent centres
at distance \(d<d_*\) satisfies \(N<A\). The distance threshold
is independent of the coefficient magnitudes and relative phase.
Also \(N\le A\) for every density operator supported on the vacuum
and one-photon levels, with equality precisely for the vacuum.

For independent standard real Gaussians \(X,Y\), put
\(R=|(X+z,Y)|\) and \(m(z)=\mathbb E R\). The inequality
\((\mathbb ER)^2>\mathbb E|R^2-1|\) holds for all \(z\ge0\).
The first Hermite chaos of \(R\) has squared norm \(m'(z)^2\),
and the gradient has squared norm one. The spectral gap on
chaoses of degree at least two bounds the variance by
\((1+m'(z)^2)/2\). A radial density bound and an exact polynomial
comparison give \(2\mathbb E(1-R^2)_+<(1-m'(z)^2)/2\).
The vacuum–one-photon Wigner and Husimi formulas reduce directly
to this inequality. Convexity of \(N\) and concavity of \(A\)
extend the result to mixed states on the same support.

The same Gaussian gap controls coalescing packets uniformly on
bounded sets of the rescaled log-magnitude ratio and phase offset
from cancellation. For the remaining parameters, the quadratic
expression \(\sqrt2 c_0c_2-c_1^2\) in the first three Fock
coefficients gives a lower bound on the distance to the coherent
orbit. Quantitative Wehrl stability transfers it to a lower bound
on \(A-1\). The Gaussian probability of the Wigner negative region
decays exponentially in the squared rescaled parameters and
bounds \(N-1\). This gives strictness outside a single bounded
parameter set at every sufficiently small separation.

For all \(d\ge2\sqrt{80}\), strictness also holds uniformly
over both nonzero coefficients and the phase. At large separation
the wrapped phase is close to uniform. Its angular mean increase
in Husimi amplitude dominates the angular mean of the Wigner
negative part by a uniform factor. The lognormal amplitude law
then gives a uniform bound when one coefficient is small.
The separated-packet estimate handles the other ratios.
Together with the fixed-separation coefficient-imbalance bound,
these results leave a compact intermediate parameter range
for the full two-packet comparison.
[Full proofs and reproducible constants](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7322322599)

## Explicit compact reduction for the two-packet problem

Let \(t=d^2/4\), let \(q\ge 0\) be the logarithm of the
larger coefficient magnitude divided by the smaller one,
and let \(\theta\in[0,\pi]\) be the relative phase up to reflection.
The strict inequality holds for every \(0<t\le 10^{-6}\),
uniformly in \(q\) and \(\theta\). A positive heat-kernel identity
bounds the square of the unnormalized Husimi term below by the
square of the signed Wigner mass plus \((\pi/4)e^{-t}t^2\).
Outside the cancellation region this controls the Wigner
negative mass via a Gaussian tail. Inside that region, an
explicit Hermite-chaos gap and fourth-order Taylor remainders
give a positive margin after rescaling.

The refined wrapped-phase and coefficient-imbalance bounds
reduce the remaining problem to
\([10^{-6},6]\times[0,30]\times[0,\pi]\) and
\([6,64]\times[0,12]\times[0,\pi]\) in \((t,q,\theta)\).
[Proof and exact constants](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7323134441)

## Phase-dependent bounds in the intermediate range

For every finite \(q\ge0\), the sharp comparison is strict throughout
each of the following regions.

| Separation \(t=d^2/4\) | Relative phase |
| --- | --- |
| \(t\ge16/5\) | All phases |
| \(t\ge3\) | \(\cos\theta\ge-3/4\) |
| \(t\ge11/4\) | \(|\cos\theta|\le1/4\) |
| \(t\ge5/2\) | \(|\cos\theta|\le1/8\) |

The first cosine coefficients of the Husimi residual and the Wigner
negative part are both nonpositive. For each sign of \(\cos\theta\),
only one first harmonic weakens the comparison. A quadratic improvement
to the comparison of uniform circle averages, lognormal martingale
monotonicity, and log-concavity then reduce these continuous regions to
scalar inequalities certified by exact rational arithmetic.

For \(0<t\le1/4\), the negative Wigner region lies within scaled
radius \(3/\sqrt8\) of the cancellation point on the real line times
the circle. Comparing its Gaussian tail to the signed heat-kernel
gain proves strictness whenever
\((q^2+\phi^2)/(2t)\ge20\), with \(\phi\in[-\pi,\pi]\) the principal
phase offset from cancellation. The remaining small-\(t\) range can
therefore be studied in bounded rescaled coordinates.
[Proofs and exact rational verification](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7323829232)

## A Hardy-space midpoint bound at small separation

For \(0<t\le1/4\) the Wigner–Husimi inequality is strict at
every finite coefficient ratio and phase. The proof conditions
on the midpoint of two independent Husimi Gaussian shifts.
Writing \(Z=x+iy\), \(h=\cosh x+\cos y\), and letting \(W\)
be a centered circular Gaussian with coordinate variance \(t\),
it gives
\[
\mathbb E_W|\cosh Z+\cosh W|-h
\ge \frac{t^2}{2h}\bigl(1-e^{-2h/t}\bigr),
\]
with value \(t\) at \(h=0\). The first two coefficients in
the angular variable give a sharp Hardy \(H^1\) lower bound
at each radius. Integrating the exponential law of the
squared radius yields this expression.

A radial upper bound on the conditional Wigner negative
mass and an explicit Gaussian tail comparison exclude the
outer region. On the remaining time and rescaled-radius
rectangles, a Bessel series and elementary moments give
strict bounds verified by outward-rounded interval arithmetic.
Combining the small- and large-separation results leaves the
two-packet problem for \(1/4<t<16/5\), with the phase
regions above and the coefficient-imbalance estimates already
covered.
[Proof and independently replayed interval certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7324280064)

## The sharp bound for the full two-coherent-state family

Every normalized nonzero vector proportional to
\(a|\alpha\rangle+b|\beta\rangle\) satisfies \(N\le A\),
with equality precisely when the resulting state is coherent.
For distinct centres and two nonzero coefficients the
inequality is strict, for every magnitude ratio, phase,
and separation.

The intermediate-separation proof compares two conditional
expectations at each Gaussian midpoint. For the Husimi term
it bounds the conditional complex modulus using convexity
and Gaussian conditional moments. For the Wigner term it
bounds the negative part by folded Gaussian rectangle masses.
An analytic comparison covers the cancellation limit and an
explicit Gaussian tail removes unbounded midpoint parameters.
On the remaining compact region, the interval certificate
covers 327 separation intervals and 150,507 accepted
rectangles. The \(t\ge16/5\) theorem above completes the
separation range.

Convexity of \(N\) and concavity of \(A\) extend the result to
finite convex mixtures of these pure states, including every
density operator supported on the span of two coherent states.
Equality again requires a coherent state.
The general single-mode conjecture remains open. The Lean
formalization is tracked in the linked request.
[Complete proof, certificate and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7324688932)

Ximing Wang separately proves the sharp inequality for all
phase-invariant single-mode states and their displacements.
[Open Quantum Problems review of the phase-invariant result](https://github.com/jpbruneton/open_quantum_problems/issues/30)

## Vacuum and an arbitrary number state

For every integer \(n\ge1\), every normalized
\(a|0\rangle+b|n\rangle\) satisfies the sharp inequality
\(N\le A\), with equality precisely for the vacuum.
Displacements translate both functionals, so the displaced
family has equality precisely at coherent states.

In Gaussian polar coordinates, the Wigner interference
term and the Husimi amplitude use the same radial factor
\((2X)^{n/2}/\sqrt{n!}\), where \(X\) is standard exponential.
The uniform angular comparison for coherent packets controls
the interference term. For \(n\ge8\), Wang's estimate for the
number-state diagonal and the convex ordering of
\(X^{n/2}/\Gamma(n/2+1)\) reduce all higher levels to one
comparison at \(n=8\). Exact incomplete gamma moments and
outward-rounded intervals prove that comparison for every
coefficient ratio. Direct bounds on the Laguerre diagonal
and the angular negative part verify \(2\le n\le7\).
The earlier vacuum–one-photon proof supplies \(n=1\).

Convexity of \(N\) and concavity of \(A\) extend the result
to countable mixtures of the displaced family. For finite
\(A\), equality requires a coherent state. This settles the
vacuum–number subproblem listed in F19. The original
conjecture for all single-mode states remains open.
[Open Quantum Problems F19](https://openquantumproblems.com/p/F19)
[Complete proof, Arb certificate and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7325251255)

## Nonvacuum Fock superpositions

The sharp comparison is strict for every superposition of
positive number states with indices \(m<n\) whenever
\(n-m\ge4\sqrt{n+2}\) or \(n\ge10{,}000\).
These statements hold at every coefficient ratio and relative phase,
and after displacement.

For separated levels, the centered second moment of the squared
associated Laguerre function is \((m+1)(n+1)+mn\). A weighted
Cauchy–Schwarz inequality bounds the absolute Wigner interference.
The normalized Husimi radial amplitudes are gamma densities whose
overlap is bounded by the midpoint gap of \(\log\Gamma\).
For neighboring high levels, the Laguerre Jacobi matrix controls
the Wigner mass outside a radial cutoff using a Chebyshev polynomial.
The angular Husimi amplitude bound retains the imbalance of the
two coefficients.

The same separated-level argument gives strictness for finite
or countable pure Fock support on positive indices \(n_j\) with
\(\sqrt{n_{j+1}+2}-\sqrt{n_j+2}\ge9/2\), whenever \(A\) is finite.
The gamma overlap decays with the squared spacing. Fourier
coefficient bounds show that finite \(A\) controls the sum of the
weighted absolute coefficients, and the Wigner estimate passes
to the limit by Fatou's lemma.
[Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7326097500)

## The sharp bound on every two-level Fock span

For every pair of distinct number levels \(0\le m<n\), every
density operator supported on their span satisfies \(N\le A\).
If \(m\ge1\), the inequality is strict for every state on the
span. If \(m=0\), equality holds exactly for the vacuum.
Displacement preserves both quantities and transports the
equality case to a coherent state.

For positive pairs, the associated Laguerre fourth moment
and gamma overlap give an analytic proof when
\((n-m)^2\ge16(m+n+4)\). A sharper circle-average bound
and high moments of the Laguerre Jacobi matrix cover all
\(m\ge750\), including overlapping radial profiles.
The remaining 83,555 pairs are covered over the entire
coefficient interval by outward-rounded bounds on radial
square integrals and direct circle quadrature. An independent
audit and full replay checked the proof and certificate.
Eliminating the angular frequency makes the comparison
independent of the relative phase. Convexity of \(N\) and
concavity of \(A\) give the mixed-state statement.

This settles the two-level Fock subproblem of F19. The
unrestricted single-mode conjecture remains open.
[Complete proof, certificate, and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176#issuecomment-7326462613)
