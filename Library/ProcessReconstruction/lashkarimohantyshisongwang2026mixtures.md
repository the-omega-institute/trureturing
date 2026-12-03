---
bibkey: lashkarimohantyshisongwang2026mixtures
authors: Nima Lashkari; Jignesh Mohanty; Bowen Shi; Yuntai Song; Zhencheng Wang
year: 2026
title: Relative entropy of mixtures of excited states in conformal field theory
doi: null
url: https://arxiv.org/abs/2612.02581v1
claim: "Section 5.5 gives a one-mode entropy lower bound for a free fermion primary and conjectures the small-mixture law for general primaries at fixed interval fraction above one half."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Interval entropy of free fermion primary mixtures

Equations (108)–(111) give the rank-one update of the interval covariance
for the single-fermion primary and its modular frequency density.
Equations (141)–(144) use one high-frequency occupation effect to give a
lower bound at scaling dimension 1/2, and Eqs. (138)–(139) give the
single-fermion exponent. Equation (148) conjectures the exponent and
logarithmic factor for general primaries. [Section 5.5](https://arxiv.org/html/2612.02581v1#S5.SS5)

At fixed interval fraction 1/2<x<1, take a product of m independent
single-fermion primaries with total dimension m/2. Restrict each species
to finitely many disjoint modular frequency bands and to its
one-particle sector. A coherent projection onto tuples of total band
index M has vacuum probability comparable to e^(−2πM) and primary
probability at least a constant times M^(m−1)e^(−2π(1−x)M). Its
finite-mode projection is even and belongs to the interval algebra.

For a small primary mixture weight t, that binary test gives a
relative-entropy lower bound of order
t^(1/x)[log(1/t)]^((m−1)/x), including the conjectured logarithmic power.
For the matching upper bound, the finite-mode primary Fock density
is a sum of a vacuum term and a positive creation-operator update.
Tensor expansion and decomposition by total modular energy bound
the high-shell trace by two-point orthogonality and the sandwiched
Hilbert–Schmidt norm of the low shells by the four-point Wick rule
and weighted Cauchy–Schwarz. This gives a finite-cutoff-uniform bound
of order λ^(1−1/x)(1+log λ)^((m−1)/x) for the hockey-stick divergence
of the primary relative to the vacuum. The integral formula gives
the same entropy order as the lower bound. Hiai's martingale
convergence theorem carries the upper bound to the interval algebra.
[Hirche–Tomamichel, Corollary 2.3](https://arxiv.org/abs/2306.12343) · [Hiai, Theorem 4.1(v)](https://arxiv.org/abs/1805.02050)

The two bounds establish the order from Eq. (148) for independent
single-fermion products of dimension m/2 at fixed interval fraction
1/2<x<1. The logarithmic factor for m≥2 comes from the multiplicity
of tuples at comparable total modular frequency. The conjecture for
general primaries remains open.
[Proofs and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1359)

## Consecutive modes in one chiral species

For a positive integer charge q, Eqs. (98)–(99) give a single chiral
Dirac primary formed by adding q consecutive modes to the sea.
The scaling dimension is q²/2. Their modular transforms share the
single-mode envelope from Eq. (111) and have polynomial factors of
degrees 0 through q−1. The rank-q Fock density update and the
four-point Wick bound for antisymmetric creation coefficients give
a cutoff-uniform hockey-stick tail with logarithmic power (q²−1)/x.
For the lower bound, projecting onto a coherent shell of separated
bands retains a Vandermonde determinant. Its squared degree
q(q−1) and the shell multiplicity of order M^(q−1) give the same
power. Thus the order of the vacuum-to-mixture interval relative
entropy is t^(1/x)[log(1/t)]^((q²−1)/x) on the chiral Dirac CAR algebra
and its even observable algebra. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370)
