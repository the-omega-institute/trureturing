---
bibkey: zhengliugarciagarcia2026nonmarkoviansyk
authors: Jie-ping Zheng; Xianlong Liu; Antonio M. García-García
year: 2026
title: Non-Markovian Many-Body Quantum Chaos
doi: null
url: https://arxiv.org/abs/2612.00645v1
claim: The Lorentz-bath strong-coupling analysis uses peak matching for the retarded ladder eigenvalue.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Strong-oscillation SYK ladder

## Verified locator

Equation (17) gives the retarded ladder equation. Section IV prescribes
a rapidly oscillating sech envelope and matches peaks for the leading
growth exponent. Section V discusses the dependence on bath memory and
points to the finite-temperature case.
[arXiv version 1](https://arxiv.org/abs/2612.00645v1) · [Section IV](https://arxiv.org/html/2612.00645v1#S4)

## Exact spectrum for the prescribed functions

The two resonant frequency windows yield a compact positive limiting
operator, with the growing mode in the even block. Its top eigenvalue
is strictly decreasing with growth rate. A positive autocorrelation
series with an explicit tail, finite Rayleigh and Schur bounds, and
a Hilbert–Schmidt truncation estimate certify the crossing
`0.34869 < λ/J < 0.35231`. The interval lies below the source's
peak-matched value near `0.3565 J`.

The gamma recurrence also excludes every single-power sech envelope
for an exact eigenfunction in the even block.
[Scribe proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#spectral-limit-of-the-prescribed-non-markovian-syk-ladder) · [Proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1312#issuecomment-7364946931)

## Finite carrier ratio

For `B = b/a` and `ℓ = λ/a`, the finite-carrier top eigenvalue differs
from the limiting one by `O(B⁻²)` uniformly on compact intervals of
nonnegative `ℓ`. The opposite signs of the first-order rail corrections
make the mixed even–odd term vanish in the limiting top Rayleigh quotient.
A uniform spectral gap bounds the remaining eigenvalue error. Convergence
of the top-eigenvalue derivative near the limiting crossing and a uniform
large-`ℓ` bound give a unique nonnegative crossing for sufficiently large
`B`, at distance `O(B⁻²)` from its limit.
[Finite-carrier proof](https://github.com/the-omega-institute/trureturing-requests/issues/1312#issuecomment-7366885609)

Transfer to the physical model requires quantitative control of the
self-consistent Green functions in a norm that controls the ladder.
Transfer of the uniqueness claim also requires derivative control.
