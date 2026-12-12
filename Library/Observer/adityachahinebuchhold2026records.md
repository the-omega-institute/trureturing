---
bibkey: adityachahinebuchhold2026records
authors: Sreemayee Aditya, Karim Chahine, Michael Buchhold
year: 2026
title: Hydrodynamics of measurement records
doi: null
url: https://arxiv.org/abs/2612.00186v1
claim: "Distinct-time moments of the monitored record follow from the averaged dynamics. Section VIII asks how charge-violating noise changes the crossover and whether the record identifies the noise."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Finite reconstruction of exchange and charge noise

Equation (16) represents a pair of outcomes at distinct times through the
averaged evolution. Section V.2 derives the diffusive variance crossover
under conservation. The noise question in Section VIII introduces a finite
relaxation rate Γ and the additional scaling variable ΓT.
[Forward identity](https://arxiv.org/html/2612.00186v1#S3.E16) · [Source question](https://arxiv.org/html/2612.00186v1#S8.I1.i4.p1)

For exchange and homogeneous local refresh on a known weighted graph,
window variances at one, two and three sampling times determine the
exchange and refresh rates. A spatial weight must see two distinct
Laplacian eigenvalues. Any nontrivial indicator window on a connected
graph has this property. With one positive lag there are distinct
compatible rates even in a three-site model. At zero exchange the
inverse has sharp square-root conditioning. The sampling interval
calibrates the rate units.

On a reflecting chain the balanced half-window gives an explicit
crossover in `DT/N²` and `ΓT`. For nonstationary preparations the same
kernel and three means recover separate homogeneous birth and death
rates, including a two-mean formula for known pure loss. The
monitored model specifies the exchange, refresh channel and clock.
The general coherent inverse remains open. The inhomogeneous path
case is treated below.
[Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#finite-reconstruction-of-exchange-and-charge-noise) · [Lean request #1258](https://github.com/the-omega-institute/trureturing-requests/issues/1258)

The forward exclusion mechanism uses the setting of Chen and the
quantum realization of Temme, Wolf and Verstraete. De Masi, Ferrari
and Lebowitz establish reaction-diffusion limits with fluctuations
for related exchange and spin-flip dynamics. The finite inverse
here uses the calibrated window spectrum and two distinct lags.
[Weighted exclusion](../StatisticalMechanics/chen2017movingparticle.md) · [Quantum exclusion](../Analytic/temme2012exclusion.md) · [Reaction-diffusion](https://doi.org/10.1007/BF01011311)


## Inhomogeneous rates from one boundary record

On a known path with positive exchange along every edge and
site-dependent refresh to the same stationary Bernoulli law, the
normalized boundary covariance is the scalar spectral transform
of the weighted Laplacian plus the diagonal refresh matrix. Exactly
\(2n-1\) distinct positive lag values suffice for a path with \(n\)
sites, and this is the least fixed exact-data count. The boundary
vector is cyclic because every off-diagonal entry is nonzero.
Interpolation recovers its scalar spectral measure, and the norms
and leading coefficients of monic Jacobi polynomials recover the
individual rates.

Bounded interpolation in the exponential basis also controls the
ordinary Jacobi moments when spectral atoms approach each other.
If the rates are bounded and every edge is at least \(\eta\), the
full inverse Lipschitz constant has sharp order
\(\eta^{-2(n-1)}\). A response from a change in the last refresh rate
must cross each weak edge twice. With independent stationary binary
pairs and a fixed confidence level, the minimax sample count for
additive precision \(\varepsilon\) has order
\(\eta^{-4(n-1)}\varepsilon^{-2}\), even when the lag of each fresh
pair is adaptive. The protocol uses a calibrated clock and a
common known refresh density.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/2006) · [Jacobi reconstruction](https://doi.org/10.1016/0024-3795(78)90086-1)

### One stationary trajectory

With every refresh rate bounded below by a positive constant and
every exchange edge at least \(\eta\), fixed-confidence estimation to
accuracy \(\varepsilon\) requires observation time of order
\(\eta^{-4(n-1)}\varepsilon^{-2}\), even when every boundary flip time
is recorded. The same order is sharp for the number of boundary
samples when the clock may choose each new gap using earlier samples.
The gaps can be arbitrarily short or long. A regular sampling clock
attains both bounds.

For two models differing only by \(\delta\) in the last refresh rate,
the observed relative entropy over a duration \(T\) is at most
\(CT\delta^2\prod_i d_i^4\) when all shared edges \(d_i\) are sufficiently
weak. The corresponding bound for \(M\) adaptive samples replaces
\(T\) by \(M\). The proof controls the conditional hidden moments
and the difference of the two filters using reciprocal products
of the edge rates. The two models have the same equilibrium
one-time law. Inference comes from the calibrated time record.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/2006) · [Pure-jump filtering](https://doi.org/10.1051/cocv/2019020)
