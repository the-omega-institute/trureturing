---
bibkey: freivogelfumagallipierratos2026cosmologypgm
authors: Ben Freivogel; Alessandro Fumagalli; Michailangelos Pierratos
year: 2026
title: A Pretty Good Measurement in Quantum Cosmology
doi: null
url: https://arxiv.org/abs/2612.00161v1
claim: "The no-handle boundary Gram is a cylinder plus a rank-one cap term. Section 6 asks how different POVMs affect probabilities and how to include multi-component states."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Verified locators

Equations (14)–(16) decompose the no-handle Gram into cylinder and cap terms with one common scalar. Equation (25) uses the norm of the projected state for the conditional no-boundary probabilities. Appendix C explains that different boundary counts may have nonzero overlap and computes the finite norm deficit of the single-universe projection. Section 6 asks about alternative natural POVMs and about tracing out unobserved components. [Gram formula](https://arxiv.org/html/2612.00161v1#S2.E14) · [Conditional probabilities](https://arxiv.org/html/2612.00161v1#S2.E25) · [Projection](https://arxiv.org/html/2612.00161v1#A3) · [Open questions](https://arxiv.org/html/2612.00161v1#S6)

## Finite observer consequences

With identity cylinder Gram, the optimality of the square-root measurement depends on the label prior and the cap moduli. An explicit two-outcome rotation can give both a larger minimum-error score and a different conditional no-boundary probability. The usual square-root and finite detection-dual criteria supply the optimization framework. [Square-root measurement](../Entropy/eldarforney2001quantumdetection.md) · [Semidefinite detection dual](https://arxiv.org/abs/quant-ph/0205178)

For an observer channel specified on a finite code, the full positive operator blocks certify local realizability of the original measurement. Equal scalar overlaps and mean Gibbs data allow different local decoding outcomes, as seen in the explicit two-qubit example. Higher-genus overlaps and the physical cosmological restriction are outside these finite results. [Proofs](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#finite-cosmology-cap-measurements) · [Cap request](https://github.com/the-omega-institute/trureturing-requests/issues/1274) · [Local-observation request](https://github.com/the-omega-institute/trureturing-requests/issues/1276)

With equal caps and a specified sector-preserving observer isometry, the tag
overlap determines the sharp worst individual-outcome error for reproducing
the original square-root measurement on arbitrary code states. A permutation
average and a positive covariant POVM yield matching bounds for every
number of labels. Restricting the effects to commute with number fixes the
optimum at the orthogonal-tag value. [Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#square-root-readout-with-a-partial-number-record) · [Original multi-component question](https://arxiv.org/html/2612.00161v1#S6.p6)

For a binary equal-cap readout with a fixed number reference and
total-number invariant effects, the trace norm of the twirled
label difference determines the optimal error on the whole code.
The optimal reference at a fixed cutoff is unique and given by a
scalar recurrence. At fixed `R>0`, the optimum error times
`(J+2)^2` tends to `(1−1/(1+R))^2 π²/4`. The `b=0` phase-alignment
sine state is prior work. The nonlinear recurrence and the sharp
constant here use the positive same-number label component.
[Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#sharp-finite-number-reference-error) · [Reference-frame precedent](https://arxiv.org/html/quant-ph/0610030v3#S5.SS4.SSS1) · [Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1276#issuecomment-7354121807)
