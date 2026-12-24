---
slug: yu-2026-weighted-graph-burning-cubic-root
bibkey: yu2026disproving
doi: null
url: https://arxiv.org/abs/2612.24508v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim
  - D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result
---

# Exact vertex-weighted burning at cubic-root growth

## Problem

Tianxing Yu asks in Question 5.2 whether the bound \(b_w(G)\le\lceil\sqrt{nw_{\max}}\rceil\) holds for fixed small values \(w_{\max}\in\{2,3,4\}\) and all orders, or more generally whenever \(w_{\max}=O(n^{1/3})\). This dossier addresses the growth clause. The precise assertion being refuted is that for every real \(C>0\) there is a natural threshold \(N\) such that every connected finite simple graph with \(n\ge N\) and uniform positive integer delay \(W\le Cn^{1/3}\) obeys the ceiling. Uniform delay is a subclass of the weights in the question and gives \(w_{\max}=W\). [Yu v1, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10)

## Motivation

The original bound with multiplicative factor \(1+o(1)\) holds when \(w_{\max}=o(n)\). The growth clause asks whether the exact rounded ceiling can already fail at the narrower cubic-root scale. The weighted objective is the minimum legal round by which all vertices are active. [Original model and bounds](../Library/GraphMetrics/abdolimasinan2026vertexweighted.md)

## Gap

Tier 1. The recorded literature search found Yu's general tree lower bound and the published additive result beyond the cubic-root scale. The first sentence of Theorem 1.3 gives a lower bound for every \(q\ge2\) and \(W\ge1\), making the threshold parameter choice accessible within the same family. [Preregistration #45100](https://github.com/the-omega-institute/trureturing/issues/45100) · [Yu v1, Theorem 1.3](https://arxiv.org/pdf/2612.24508v1#page=2)

## Route

Take \(q\ge2\), \(W=2q+1\), and \(s=q^2\). Attach two paths of length \(q\) to each vertex of a core path on \(s\) vertices. The order is \(n=q^2W\). The last two vertices of each arm give \(4q^2\) distinct marked vertices.

For any source calendar at deadline \(qW\), the final \(W\) rounds have radius zero and the earlier \((q-1)W\) rounds each have radius at most \(q-1\). Their per-source marked-vertex bounds are one and two respectively. The union therefore covers at most \((2q-1)W=4q^2-1\) marked vertices. The upper bound applies even when a calendar repeats a source or selects an already active vertex. It rules out all legal calendars as well.

The exact ceiling is \(qW\), since \(nW=(qW)^2\). For \(q\ge2\), \(W^2<8q^2\), yielding \(W<2n^{1/3}\). The orders are unbounded. Taking \(C=2\) supplies a witness against each threshold \(N\). [Yu v1, Proposition 2.1 and §3.2](https://arxiv.org/pdf/2612.24508v1#page=5)

## Falsifier

A legal calendar completing this tree by \(qW\) for any \(q\ge2\) would falsify the claimed obstruction. A round-index error, terminal collision, or a short ball exceeding its stated capacity would invalidate the counting proof. A bounded family or a family violating the delay bound would fail to refute the eventual assertion.

## Evidence

The Lean claim and its literal negation are `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim` and `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result`. The family theorem `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.cubicRoot_counterexample` supplies the five clauses for every \(q\ge2\), with a tree witness. The typed resolution edge names only `result`.

## Triage

### What the settlement shows

- **Proved by `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result`.** Cubic-root growth permits counterexamples of arbitrarily large order. The exact obstruction is a one-vertex deficit in the terminal-covering capacity at the deadline, which forces an excess of at least one round.
- **Derived from `D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.cubicRoot_counterexample`.** The ratio \(W/n^{1/3}\) is \((2+1/q)^{2/3}\), because \(n=q^2W\). It approaches \(4^{1/3}\) from above. Thus this same family supplies counterexamples for every constant \(C>4^{1/3}\) at sufficiently large orders. Its delay also satisfies \(W/n=1/q^2\), so it lies within the published \(w_{\max}=o(n)\) multiplicative regime.
- **Published surviving bounds.** The Hamiltonian-path ceiling in Corollary B.3 and the asymptotic \(1+o(1)\) estimate of Theorem 3.6 remain applicable on their stated domains. The paper's additive-divergence result for exponents above \(1/3\) has a different conclusion from the one-round minimum excess proved here. [Original paper v1](https://arxiv.org/abs/2612.02839v1) · [Yu v1, Theorem 1.3(b)](https://arxiv.org/pdf/2612.24508v1#page=3)
- **Open in this settlement.** Fixed maximum delays \(2,3,4\), the exact-ceiling question for \(o(n^{1/3})\), the behavior at constants \(C\le4^{1/3}\), and additive-gap sharpness at cubic-root scale. Yu's Question 5.1 concerning the extremal multiplicative constant and the original spider question are separate. [Yu v1, §5](https://arxiv.org/pdf/2612.24508v1#page=10)

## ASSUMED-UNVERIFIED

Literature completeness and independent priority beyond the search recorded in #45100 remain unverified.
