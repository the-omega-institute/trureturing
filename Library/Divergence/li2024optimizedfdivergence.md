---
bibkey: li2024optimizedfdivergence
authors: Haojian Li
year: 2024
title: Monotonicity of optimized quantum f-divergence
doi: 10.1007/s11128-024-04376-z
url: https://arxiv.org/abs/2104.12890v3
claim: The introduction and conclusion ask whether optimized quantum f-divergence satisfies data processing for every positive trace-preserving map. Theorem 2.2 uses a Schwarz hypothesis on the adjoint.
strata_touched: []
license: citation-only
triage: anchor
---

# Data processing for optimized quantum f-divergence

For the shifted resolvent $f_s(x)=(x+s)^{-1}$ with $s>0$, the
optimized divergence is the minimum of
$c^2+s^{-1}d_B(\rho,Z)^2$ over $c\geq0$ and
$0\preceq Z\preceq c^2\sigma$. Here $d_B$ uses ordinary root
fidelity of positive matrices. Optimizing over the auxiliary state
first gives a squared trace norm. Dualizing it and optimizing the
polar factor gives the Bures formula. A positive trace-preserving
map preserves the constraint and contracts the objective.

Every operator anti-monotone generator satisfies data processing
for decomposable trace-preserving maps. Auxiliary-state concavity
allows block pinching under the common trace constraint. A
completely positive flagged map, transposition on one summand
and the channel that discards the flag then give the inequality.
A degree-one matrix Fejér–Riesz factorization gives a decomposable
interpolant for qubit pairs, so either Hilbert-space dimension may
be at most two with the other arbitrary. The input interpolation
also applies to common block algebras of block size at most two.
For a pair with a rank-one argument, a common limiting optimizer
for the Löwner resolvent kernels gives data processing for all
positive trace-preserving maps and all admissible generators.

The finite-mixture formula uses a single constrained Bures
projection on a larger space. Its first argument has a pure
register factor. Contraction under an arbitrary positive map on
the other factor remains open in this approach.

[Li, original question and Theorem 2.2](https://doi.org/10.1007/s11128-024-04376-z)
· [Wilde, concavity and channel data processing](https://arxiv.org/abs/1710.10252)
· [Complete proofs and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1220)

## The exact quadratic term at equality

For a finite positive mixture of shifted resolvents, the common
auxiliary optimizer depends smoothly on the first argument near a
positive definite reference state \(\sigma\). Completing the square
for each spectral pair leaves a weighted variance in the reciprocal
shifts. A compression of a diagonal resolvent on the index space
expresses the resulting quadratic form as a positive combination of
the arithmetic and symmetric resolvent metric kernels.

The inverse of each symmetric resolvent metric is a convex
combination of the arithmetic and harmonic kernels. The
self-adjoint Kadison inequality for the adjoint and for the
state-normalized map gives contraction of these two inverse
kernels. This proves contraction of the exact quadratic term for
every positive trace-preserving map, including outputs with smaller
support. For a positivity-improving map the contraction is strict on
nonzero traceless tangents. At each strictly positive reference state
the finite-mixture data-processing inequality then holds throughout
a neighborhood of equality. The finite-separation question for
general positive maps remains open.
[Proof, finite spectral weights and support reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1220#issuecomment-7340933728)
