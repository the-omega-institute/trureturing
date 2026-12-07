---
bibkey: liehromerpineautaylor2026purestate
authors: Lukas Liehr, Daniel Omer, Ben Pineau, Mitchell A. Taylor
year: 2026
title: "Informational completeness for pure quantum states: minimality and stability"
doi: null
url: https://arxiv.org/abs/2612.01251v1
claim: Theorems 1 and 2 give two-setting uniqueness and five-setting uniform stability in separable atomless L². Proposition 6 excludes two-setting uniform stability.
strata_touched:
  - D5/S3/Quantum/Analysis/Wigner/GaussianPackets
  - D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy
license: citation-only
triage: anchor
---

# Informational completeness for pure quantum states: minimality and stability

Theorem 1 resolves the Wright conjecture and gives a two-setting
informationally complete measurement of pure states. Theorem 2 uses
five settings for uniform stability in the source's L² modulus norm.
Proposition 6 proves that every two-setting family fails this stability
condition. Section I.2 asks whether three or four settings suffice.
[Source §I.2](https://arxiv.org/html/2612.01251v1#S1.SS2.p6.1) · [Lean companion](https://github.com/lukasliehr/Informational-Completeness)

For structured settings, one can rule out a state-independent inverse
Lipschitz constant by partitioning the unitaries into two jointly
localizing groups. An averaging argument chooses approximately disjoint
inputs in every measurement, then an orthogonal sign pair has arbitrarily
small modulus discrepancy. Metaplectic transformations, bounded uniformly
continuous position multipliers, Weyl translations and compact operators
generate a norm-closed operator algebra to which the localization proof
applies. Right composition by one fixed unitary per group preserves the
obstruction. The existence question for arbitrary triples and quadruples
remains open.

Even the supremum over all quadrature angles allows arbitrarily
small discrepancies for two orthogonal pure states. Two families of
coherent packets with distinct pairwise difference slopes give a
uniform overlap bound. The same consequence follows from the published
vacuum/high-Fock tomogram and the compact-interval Hermite estimates.
Dense-angle informational completeness and this instability are
compatible.
[Proof](../../Blueprint/D5/S3/Quantum/Analysis/Wigner/GaussianPackets.md#instability-of-structured-pure-state-measurements) · [Formalization request #1247](https://github.com/the-omega-institute/trureturing-requests/issues/1247) · [Tomogram](https://arxiv.org/html/1101.1689v2#S0.E4) · [Hermite estimates](https://arxiv.org/abs/2102.01100) · [Informational completeness](https://arxiv.org/abs/0712.0291)

## Uniform stability on the real form

Three conjugation-preserving settings, one of which can be the identity,
give uniform modulus stability for all wavefunctions that are real up
to a global phase. The inverse Lipschitz constant is at most 2³³ on
nonzero separable atomless L². Real Haar small-ball bounds give the
finite-dimensional estimate. Uniform fourth moments and the lattice
expressions with inverse operators preserve the estimate and
surjectivity in the atomless limit.

Two conjugation-preserving settings fail uniform stability even on
real unit vectors, so three settings are optimal within that operator
class. The constructed triple has no jointly localizing pair. It still
has orthogonal complex conjugate inputs with equal data across all
three settings, establishing a limitation of the localization
criterion. The arbitrary complex three- and four-setting stability
problem remains open.
[Proof](https://github.com/the-omega-institute/trureturing-requests/issues/1247#issuecomment-7368512326)
