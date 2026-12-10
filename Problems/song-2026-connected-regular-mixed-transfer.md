---
slug: song-2026-connected-regular-mixed-transfer
bibkey: song2026mixedtransfer
doi: 10.48550/arXiv.2610.08333
url: https://arxiv.org/abs/2610.08333v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/WeldedColumnEvolution.central_defect_column_evolution
---

# Song’s Question 4 for connected regular mixed graphs

## Problem

Which finite sets $\Lambda\subseteq\mathbb R/\mathbb Z$ containing zero and satisfying $\cos(2\pi(x-y))\in\mathbb Q$ for all $x,y\in\Lambda$ arise as the complete normalized transfer-time set of a nonstationary periodic vertex in a connected regular mixed graph? This is the first branch of [Song’s Question 4](https://arxiv.org/html/2610.08333v1#Thmquestion4).

## Motivation

An isometric column inclusion can preserve selected transition amplitudes under a graph enlargement. The regularization needs this control at every real time and must exclude new modulus-one destinations.

## Gap

Theorem 1.1 (iv) → (ii) gives a connected unweighted oriented realization at a nonstationary periodic source with return phase $+1$ at its least positive period. Theorem 1.1 (i) → (iv) gives necessity for connected mixed graphs, including their regular subclass. [Song’s Theorem 1.1](https://arxiv.org/html/2610.08333v1#S1.Thmtheorem1)

## Route

Construct the phase-one oriented witness by Song’s route. A cosine polynomial with nonnegative rational coefficients and positive weights at frequencies zero and one gives a rational orthonormal frame on one skew orbit. Embed that frame into coordinates, keep the source component and clear denominators. Signed cyclic selection on the Cartesian square realizes the exact marked transfers and excludes other destinations. [Song’s construction](https://arxiv.org/html/2610.08333v1#S5.SS3)

Apply the frozen regularization to the resulting `OrientedTimeRealization Λ`. The signed Cartesian square on marked diagonal vertices squares the original amplitudes. At every real time $t$, the regular lift gives the squared marked amplitudes from the original walk at time $rt$, for an even integer $r\ge 2$. The modulus of every off-mark amplitude is at most $1/r$. The least positive return to the source line becomes $T/r$ with phase $+1$. The identity $t/(T/r)=rt/T$ preserves the entire subset $\Lambda$ of the circle, including irrational residues.

## Falsifier

A new modulus-one destination outside the marked image, a lost real transfer time after rescaling, or a shorter positive return than $T/r$ would invalidate the regularization argument. The checked transfer and return equivalences quantify over all real times.

## Evidence

`orientedRealization` formalizes the phase-one sufficiency implication of Song’s Theorem 1.1. `songRegularOrientedTimeRealization` applies the frozen regularizer with that proof. For every `SongAdmissible Λ`, the output has connected signed support of positive regular degree, least positive line return with phase $+1$, and the full normalized set $\Lambda$. The signed adjacency $A$ gives Song’s Hermitian adjacency $iA$, so the oriented output is a mixed graph witness. [Lean source](../D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.lean) · [Frozen regularizer](../D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.lean) · [Implementation issue](https://github.com/the-omega-institute/trureturing/issues/42748)

## Triage

All admissible sets are realizable in the connected regular mixed branch. Song’s published mixed-graph implication supplies necessity. [Source note](../Library/QuantumRouting/song2026mixedtransfer.md)

## ASSUMED-UNVERIFIED

The mixed-graph necessity implication is cited from Theorem 1.1 (i) → (iv). The Lean sufficiency theorem uses the published admissibility condition and does not depend on that implication. [Song’s Theorem 1.1](https://arxiv.org/html/2610.08333v1#S1.Thmtheorem1)
