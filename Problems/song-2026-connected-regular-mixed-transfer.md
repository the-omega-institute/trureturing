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

Theorem 1.1 (iv) → (ii) gives a connected unweighted oriented realization at a nonstationary periodic source with return phase $+1$ at its least positive period. The Lean sufficiency declaration takes precisely this implication as an argument, `∀ Λ, SongAdmissible Λ → Nonempty (OrientedTimeRealization Λ)`. Theorem 1.1 (i) → (iv) gives the separate necessity direction for connected mixed graphs, which applies to their regular subclass. [Song’s Theorem 1.1](https://arxiv.org/html/2610.08333v1#S1.Thmtheorem1)

## Route

Start with any `OrientedTimeRealization Λ`. The signed Cartesian square on marked diagonal vertices squares the original amplitudes. At every real time $t$, the regular lift gives the squared marked amplitudes from the original walk at time $rt$, for an even integer $r\ge 2$. The modulus of every off-mark amplitude is at most $1/r$. The least positive return to the source line becomes $T/r$ with phase $+1$. The identity $t/(T/r)=rt/T$ preserves the entire subset $\Lambda$ of the circle, including irrational residues.

## Falsifier

A new modulus-one destination outside the marked image, a lost real transfer time after rescaling, or a shorter positive return than $T/r$ would invalidate the regularization argument. The checked transfer and return equivalences quantify over all real times.

## Evidence

`regularize_oriented_time_realization` proves the regularization for every supplied oriented realization, independently of Song’s existence implication. Its output has connected signed support of positive regular degree and the same normalized set. `song_regular_oriented_realization` applies this to each admissible set given the universal existence premise. [Lean source](../D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.lean) · [Implementation issue](https://github.com/the-omega-institute/trureturing/issues/42748)

## Triage

All sets satisfying the rational-cosine condition are realizable in the first branch. Sufficiency combines Song’s published oriented realization with the Lean regularization, whose output is already oriented. Necessity is Song’s published mixed-graph implication.

## ASSUMED-UNVERIFIED

The Lean classification route uses the published existence implication through the explicit premise above. The mixed-graph necessity direction is taken from the paper. [Source note](../Library/QuantumRouting/song2026mixedtransfer.md)
