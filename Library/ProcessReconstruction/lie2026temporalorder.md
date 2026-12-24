---
bibkey: lie2026temporalorder
authors: Seok Hyung Lie
year: 2026
title: "Testing temporal order, memory, and entanglement with quantum states over spacetime"
doi: null
url: https://arxiv.org/abs/2612.13442v1
claim: "Theorem 1 characterizes a specified two-event order with initially correlated quantum memory by reshuffled block positivity. Appendix VIII.A asks for a corresponding criterion for longer fixed-order event chains."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Fixed-order realizability from a finite event tensor

A trace-one tensor of complex interferometric correlators admits a
specified order exactly when its ordered completely bounded norm
is at most one. At the cut following event k, compress the forward
words or backward words according to the smaller coefficient space.
This gives a test ancilla bounded by the maximum, over cuts, of the
smaller product of squared local dimensions. The two-event case
recovers the paper's reshuffled positive block matrix.

The equivalent PSD formulation uses the deterministic comb recursion
in matrix-unit history coordinates. It constructs inter-event
isometries from feasible Gram matrices. Their ranks bound retained
memory in pure isometric realizations.
[Source question](https://arxiv.org/html/2612.13442v1#A8.SS1) · [Comb normalization](../QuantumChannels/chiribella2009networks.md) · [Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/2025)

A diagonal three-event tensor of local dimensions 6, 8 and 2 passes
all scalar interferometric tests and has product maximally mixed
pair marginals. A shared qubit gives a single linear witness that
excludes mixtures of the six definite orders. The construction
separates pairwise observations from a compatible quantum process
without assigning a time scale or an energy.
[Three-event witness](https://github.com/the-omega-institute/trureturing-requests/issues/2025)

## Input memory requirements

For equal event dimensions d, the largest singlet score at input
memory dimension r is the maximum over 0 ≤ x ≤ 1 of
[x/r+(r−1/r)sqrt(x)+sqrt(r(d−r)(1−x))]/d. Environment filtering
reduces the optimization to uniform input Schmidt coefficients.
An anchored polar isometry attains the maximum. With a free
classical label it gives the exact isotropic threshold. The
r=1 case recovers Hoogsteder-Riera's isotropic boundary.

For a specified record with arbitrary mixed preparations, the
minimal total input dimension is the least feasible rank of an
extended comb's preparation marginal. A protected copy of the
input enforces preservation of its full matrix algebra. With a
diagonal auxiliary record the resulting input cost is the complex
PSD rank of its probability matrix. A trine example has total
quantum input dimension two and orthogonal classical input
dimension three.
[Rank-one isotropic boundary](https://arxiv.org/html/2611.18001v1) · [Sharp bounds and mixed-input characterization](https://github.com/the-omega-institute/trureturing-requests/issues/2027)

## Complete states in the one-coherence qubit family

Rational certificates put the threshold in [0.9026213794,0.902622827954).
The lower bound uses a trace sum of
squares in arbitrary dimension. The upper witness uses fourteen
local ancillary levels. States with two distinct positive Schmidt weights
have an exact threshold, whose minimum is 0.9026796533. The
unrestricted threshold remains open. For the unrestricted test one
may restrict to bipartite contractions with one isometric block.
The reduction preserves the defect of the input contraction while
doubling the ancillary dimension of the resulting witness.
[Completeness certificates and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/2026) · [Isometric block and fidelity proofs](https://github.com/the-omega-institute/trureturing-requests/issues/2026#issuecomment-7649182460)
