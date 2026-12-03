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

## Self-consistent Green functions

At fixed `J, Λ > 0` and `b = √(μΛ/π)`, the normalized causal Dyson
solution has a symmetric nonnegative spectral measure. On every fixed
finite time interval its real retarded amplitude is
`q(t) cos(bt) + O(b⁻¹)`. The resonant cubic coefficient gives
`q′ = −(3J²/64)(q³ ∗ q)` and `q(0) = 1`, the isolated infinite-temperature
SYK equation at coupling `√3 J/4`. The initial derivatives of `q` rule out
a sech envelope at every scale.

A modulated Rayleigh test transfers an isolated-ladder lower bound to
the self-consistent ladder. The finite-coupling bath density gives
compactness and Cauchy averaging of frequency shifts gives strict
spectral decrease with the growth rate. At sufficiently large `b`,
the principal physical eigenvalue crosses one exactly once on positive
growth rates, with `λ > 5√3 J/32`.

For the matching spectral upper bound, positive frequency measures allow
local root-mean-square averaging of nonnegative test functions. The
resulting correlations are equicontinuous on fixed windows, so the
shifted rung measures converge uniformly on those tests. The principal
spectral values converge at each positive growth rate. The three-lines
theorem gives strict decrease of the isolated spectral norm, so the
physical crossing converges to `√3 J/4` times the isolated unit-coupling
crossing. A certified numerical value for the latter remains open.
[Self-consistent envelope and crossing](https://github.com/the-omega-institute/trureturing-requests/issues/1334) · [Proof of the limiting exponent](https://github.com/the-omega-institute/trureturing-requests/issues/1334#issuecomment-7367446932)
