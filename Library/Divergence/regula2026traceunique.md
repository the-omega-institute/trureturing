---
bibkey: regula2026traceunique
authors: Bartosz Regula
year: 2026
title: Trace distance as the unique extension of total variation distance
doi: null
url: https://arxiv.org/abs/2612.00150v1
claim: Theorem 1 characterizes trace distance by commuting-state consistency, data processing, and the triangle inequality. Appendix A reduces the maximal reverse-test problem to three labels.
strata_touched:
  - D5/S3/Quantum/Dynamics/BaseNormContraction
  - D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction
license: citation-only
triage: anchor
---

# Trace distance as the unique extension of total variation distance

## Verified locator

Theorem 1 applies to density operators in finite dimensions.
Equations (8)–(14) divide a segment between full-rank states into
steps with attaining reverse preparations. Mixing with the maximally
mixed state extends the conclusion to singular states. Appendix A
uses three classical labels for the reverse preparation.
[Source](https://arxiv.org/abs/2612.00150v1)

## Fixed-carrier results

The fixed-dimension extension gives a sharp threshold. Three orthogonal
basis labels let dimensions at least three reproduce the reverse
preparations with same-dimension channels. In dimension two the
Bloch-chord construction gives an exact second metric that agrees with
classical variation on commuting pairs and contracts under every
qubit-to-qubit channel. On a finite process set the compact-convex
argument characterizes half the strategy norm when the full tester
family and random selection of three complete strategies are admitted.
Chiribella, D’Ariano and Perinotti give the operational comb distance.
Gutoski gives the strategy norm order characterization and Jenčová gives
the channel base-norm formulation. Classical randomization is a premise about the available
operations on the chosen process set.
[Process and qubit proofs](../../Blueprint/D5/S3/Quantum/Dynamics/BaseNormContraction.md#three-label-calibration-for-finite-process-distance) · [Chiribella, D’Ariano and Perinotti](https://arxiv.org/abs/0904.4483v2) · [Gutoski](https://arxiv.org/abs/1008.4636) · [Jenčová](https://arxiv.org/abs/1308.4030) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1291)

On the closed Euclidean Bloch ball, the explicit countermetric satisfies
binary preparation calibration and contracts under all ball-preserving
affine endomorphisms. The proof includes the chord bound and an exact
rational witness of strict distance domination.
[Lean statement and proof](../../Blueprint/D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.md)
