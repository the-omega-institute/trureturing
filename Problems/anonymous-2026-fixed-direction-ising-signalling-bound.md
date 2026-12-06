---
slug: anonymous-2026-fixed-direction-ising-signalling-bound
bibkey: anonymous2026classicalfeedback
doi: 10.5281/zenodo.24763416
url: https://github.com/ipitchford/classical-feedback-gravity-phase-gate/blob/e570cbe5987db8bda52ea1996102e8c0675aac6f/manuscript.tex
triage: theorem
motivation_gids:
  - D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result
---

# A binary readout separates the noisy Ising channel beyond the signalling floor

## Problem

The paper asks, “Whether the bound is the exact fixed-direction optimum is left open.” Can an Alice-to-Bob classical simulator approach the signalling bound of Proposition 6 for every choice of gate and calibrated final dephasing? The lower bound itself follows from Alice’s marginal. The explicit question asks whether it always gives the optimum. [Source and locator](../Library/ProcessReconstruction/anonymous2026classicalfeedback.md)

## Motivation

A simulator restricted to classical messages, local operations and shared randomness preserves separability on a product input before the trusted final noise. Detecting a joint probability imposes an additional test of the same physical simulator. [Experimental replay](https://github.com/the-omega-institute/trureturing-experiments/pull/974)

## Gap

Before the Lean implementation, the [experiment issue](https://github.com/the-omega-institute/trureturing-experiments/issues/973) recorded the universal fixed-direction question, and [the formalization issue](https://github.com/the-omega-institute/trureturing/issues/40584) fixed the rational phase, noise factors, target Born probability, planned separable-state bound and trace-to-diamond step. Both cite the source. The formalization preregistration omitted a tier and a separate literature-search record. Subsequent source review classifies this December 2026 manuscript question in the recent-paper tier. The release page lists the exact fixed-direction distance as open. The new mathematical content here is the calibrated binary measurement bound over all convex mixtures of product states and its strict channel-distance consequence. [Publication and open question](https://evidencepress.org/releases/classical-feedback-gravity-phase-gate/)

The fixed-direction bound uses two computational inputs for Bob. Its tightness does not follow from the paper’s attainable classical optimum with a randomized message direction. The counterexample fixes Alice’s retention to one half, Bob’s to one and the relative gate phase to (4+3i)/5.

## Route

Feed the balanced product input into the target and simulator. The projector with amplitudes 1/2 on even parity and (5−12i)/26 on odd parity has target probability 363/520. Its Pauli decomposition uses settings XX, YZ and ZY. On any product state the same probability after final dephasing is at most 216/407. The estimate follows from the Bloch ball and a quadratic bound and extends to finite mixtures. A binary probability difference lower-bounds the output trace distance, hence the stabilized channel distance.

## Falsifier

Uniform saturation would give a simulator lying within any positive tolerance of 3/20 in half-diamond distance. Taking tolerance 1/100 already contradicts the observed gap.

## Evidence

The Lean result quantifies over completely positive trace-preserving simulators whose output on the balanced preparation is separable. Its fixed dephasing and Ising interaction are actual Kraus channels. The example has a one-dimensional reference and uses the repository’s full reference-stabilized channel distance. [Formal source](../D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.lean) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40584)

## Triage

The universal saturation claim is false. Proposition 6 remains a valid signalling bound, and there is a written attaining protocol when the total retention of Bob is at most Alice’s final retention. This includes the equal-arm example. The experiment provides the proof and a numerical replay. [Attaining protocol and replay at the merged revision](https://github.com/the-omega-institute/trureturing-experiments/blob/cbf877a85d1ae5138e1aa0188df772113550d109/experiments/quantum-geometry/README.md) · [Experiment 972](https://github.com/the-omega-institute/trureturing-experiments/pull/972). The result concerns classical communication under specified state preparation and final noise. Attribution to a gravitational mediator requires independent physical assumptions.

## ASSUMED-UNVERIFIED

The trusted final dephasing and parity-dependent gate are calibrated model inputs. The proof assumes separability of the simulator output on the specified product preparation. No apparatus calibration or mediator identification is supplied.
