---
bibkey: goyalsigman2012bernstein
authors: Vineet Goyal and Karl Sigman
year: 2012
title: "On simulating a class of Bernstein polynomials"
doi: 10.1145/2133390.2133396
url: https://doi.org/10.1145/2133390.2133396
claim: "According to the abstract, a Bernoulli variable of bias f(p) can be simulated from a number of independent samples of bias p that is computable in advance if and only if f is a Bernstein polynomial with coefficients between 0 and 1."
strata_touched:
  - D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients
license: citation-only
triage: anchor
---

# Simulation with a number of coin tosses fixed in advance

Only the abstract was read. It considers independent Bernoulli samples of unknown bias $p$ and asks
when a finite number of samples, computable in advance, suffices to simulate a Bernoulli variable
with bias $f(p)$. The answer given is that this is possible if and only if $f$ is a Bernstein
polynomial with coefficients between $0$ and $1$.

The abstract does not relate the degree of the Bernstein polynomial to the number of samples, and it does
not mention values in a general interval $[\alpha,\beta]$. The equivalence for $N$ bits and an
arbitrary interval in the module listed above is derived there. It is related to this result and is
not attributed to it.

## Locator

ACM Transactions on Modeling and Computer Simulation 22(2) (2012), 1–5.
[DOI](https://doi.org/10.1145/2133390.2133396)
