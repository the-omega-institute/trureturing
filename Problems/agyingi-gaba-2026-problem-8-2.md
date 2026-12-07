---
slug: agyingi-gaba-2026-problem-8-2
bibkey: agyingigaba2026smythcompleteness
doi: null
url: https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2
---

# Agyingi–Gaba Problem 8.2 on exact Kleene iteration stages

## Problem

Which countable ordinals are the exact first fixed stage of transfinite Kleene iteration from bottom for a nonexpansive self-map of a bounded \(q\)-hyperconvex \(T_0\) quasi-metric space? The order is \(x\le_d y\) exactly when \(d(x,y)=0\). Iteration starts at its least element, applies the self-map at successors, and takes the supremum of all earlier iterates at each nonzero limit. [Agyingi–Gaba, Problem 8.2](https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2)

## Motivation

The source's Example 6.4 realizes \(\omega+1\). General transfinite stabilization results establish eventual fixedness under suitable hypotheses. Here the target is a prescribed first stage, with a single construction that handles zero, successors and limits. [Agyingi–Gaba, §6](https://arxiv.org/html/2611.32417v1#S6)

## Gap

The cube in Lemma 2.4 supplies the directed metric and the specialization order. To prescribe a stage, a self-map must obey the directed nonexpansiveness inequality for every ordered pair in the full real cube, and its entire orbit must have the prescribed stopping time. [Agyingi–Gaba, §2](https://arxiv.org/html/2611.32417v1#S2)

## Route

For a set-sized ordinal \(\alpha\), take \(X=[0,1]^{\{\beta:\beta<\alpha\}}\) and \(d(x,y)=\sup(\{0\}\cup\{(x_\beta-y_\beta)_+:\beta<\alpha\})\). The bounds, triangle inequality and zero relation follow from the coordinate inequalities. Antisymmetry yields \(T_0\), and the coordinatewise complete lattice gives bottom and suprema.

For arbitrary centers \(x_j\) and radii \(r_j,s_j\ge 0\), require \(d(x_j,x_k)\le r_j+s_k\) for every \(j,k\). Put \(z_\beta=\sup(\{0\}\cup\{x_{j,\beta}-r_j:j\in J\})\). Each term is at most one. The term indexed by \(j\) gives the lower bound \(z_\beta\ge x_{j,\beta}-r_j\). Compatibility for \((k,j)\) gives the upper bound \(z_\beta\le x_{j,\beta}+s_j\). The empty family yields the all-zero point.

Set \(T(x)_\beta=\inf_{\gamma<\beta}x_\gamma\) in the unit interval lattice, with empty infimum one. If \(\delta=d(x,y)\), then \((T(x)_\beta-\delta)_+\) is a lower bound for every predecessor value of \(y\). Hence \(d(Tx,Ty)\le\delta\).

The orbit at \(j\) is the indicator of \(\beta<j\). Every predecessor of \(\beta\) lies below \(j\) exactly when \(\beta\le j\), giving the successor step. At a nonzero limit \(j\), a coordinate \(\beta<j\) was already one at \(\beta+1<j\), and any other coordinate is zero at each earlier stage.

## Falsifier

The exact stage formula would fail if there were a fixed iterate before \(\alpha\), or if the iterate at \(\alpha\) were still changing. Coordinate \(j\) itself changes from zero to one between \(j\) and \(j+1\) when \(j<\alpha\). At and above \(\alpha\) the orbit is top, which the infimum map fixes. At \(\alpha=0\) the cube has just one point.

## Evidence

The proved declaration is `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2`. It provides the distance bound, the specialization-order equivalence, the diagonal, triangle and \(T_0\) clauses, the arbitrary-family ball intersection, directed nonexpansiveness, all three iteration clauses, the fixed-stage equivalence for every ordinal stage, and the exact coordinate formula. The complete lattice is the usual function lattice of copies of the real unit interval. Lean's separate universes for the ordinals and the center family avoid any finite or countable family restriction.

## Triage

### What the settlement shows

The proved orbit formula identifies the first fixed stage with the length of the coordinate order. All countable ordinals occur, and the same proof gives every set-sized ordinal, including zero. For \(\alpha>\omega\), the formula makes the supremum of the finite iterates equal to the stage-\(\omega\) point, which still changes at coordinate \(\omega\). This gives examples of the behavior in Problem 8.1. Its universal existence question for each space failing Smyth completeness is open in this dossier. [Agyingi–Gaba, §8](https://arxiv.org/html/2611.32417v1#S8)

## ASSUMED-UNVERIFIED

Publication priority beyond the literature search recorded in the problem issue is unverified. [Problem record](https://github.com/the-omega-institute/trureturing/issues/36839)
