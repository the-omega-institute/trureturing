---
bibkey: nist2026dlmfbesselkintegral
authors: NIST Digital Library of Mathematical Functions
year: 2026
title: Modified Bessel functions, integral representations
doi: 10.18434/T4J30S
url: https://dlmf.nist.gov/10.32.E9
claim: "DLMF 10.32.9 gives the hyperbolic integral representation of the modified Bessel function K. DLMF 10.40.2 gives its large-argument expansion at fixed order."
strata_touched:
  - D5/S3/Analytic/Bessel/FixedOrderAsymptotic
  - D5/S3/Analytic/GammaGammaNBU/Result
  - D5/S3/Analytic/GauntBesselTail/Result
license: citation-only
triage: anchor
---

# Modified Bessel K as a hyperbolic integral

## Verified locator

https://dlmf.nist.gov/10.32.E9

DOI: 10.18434/T4J30S.

Equation 10.32.9:

> K_ν(z) = ∫_0^∞ exp(−z cosh t) cosh(νt) dt, |ph z| < ½π

For real $z>0$ and real $\nu$ the integral is real. In particular,
$K_0(z)=\int_0^\infty\exp(-z\cosh t)\,dt$.

For fixed real order $\nu$ and real $z\to+\infty$,
[DLMF 10.40.2](https://dlmf.nist.gov/10.40.E2) has leading term
$\sqrt{\pi/(2z)}e^{-z}$ because the coefficient $a_0(\nu)$ is one. The
normalized limit $\sqrt{z}e^z K_\nu(z)\to\sqrt{\pi/2}$ uses the same
hyperbolic integral. It applies separately to the fixed orders zero, one and
two in the synchronization tail and weight.
