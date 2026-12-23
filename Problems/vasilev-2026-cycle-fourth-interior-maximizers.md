---
slug: vasilev-2026-cycle-fourth-interior-maximizers
bibkey: vasilev2026cyclepowers
doi: 10.55630/mem.2026.55.078-084
url: https://arxiv.org/abs/2601.06912v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.classification
  - D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation.graphPower
---

# Maximizers of induced edges in the fourth power of a cycle

## Problem

After Theorem 1 on printed p. 79, Vasilev writes, “Note that Theorem 1 does not provide the classification of maximizers, which remains an open question.” Fix the power at four. For every cycle length $n\ge10$ and size $5\le k\le n-5$, characterize the $k$-sets that maximize the number $e(U)$ of induced undirected edges. Distinct vertices are adjacent when their shortest-walk distance in the base cycle is at most four. [Versioned paper](https://arxiv.org/html/2601.06912v1#S1.p4.1) · [Proceedings, p. 79](https://doi.org/10.55630/mem.2026.55.078-084) · [Library note](../Library/AdjacencyProduct/vasilev2026cyclepowers.md)

## Motivation

Theorem 1 gives interval optimality. A cyclic interval in this size range induces $k-d$ edges at each distance $1\le d\le4$, giving $4k-10$ edges. At length ten the complementary graph is the antipodal matching, which gives a separate family of attaining sets. [Theorem 1](https://arxiv.org/html/2601.06912v1#S1.Thmtheorem1) · [Qualified problem #41076](https://github.com/the-omega-institute/trureturing/issues/41076)

## Gap

The equality condition for arbitrary vertex sets is the clause addressed here. Makai, Pasch, Petrova and Schiller prove interval optimality for fixed powers $r\ge4$ on sufficiently large cycles. The spectral follow-up applies Vasilev’s bound. These comparisons give no equality classification for the stated fourth-power range. [Makai–Pasch–Petrova–Schiller, Lemma 10](https://arxiv.org/html/2502.14515v1#Thmtheorem10) · [Spectral follow-up](https://arxiv.org/html/2601.17519v2#S1.p6.1)

## Route

At each selected vertex, the four preceding positions supply four candidates. Selected predecessors count induced edges once, while unselected predecessors each contribute one unit of charge. The sum of induced edges and charges is $4k$.

One zero-to-one transition characterizes an interval. The cube gives $3k-6$ edges on that interval and distance four adds $k-4$. At least two transitions force total charge at least eleven when $n\ge11$ and both colors occur at least five times. To prove the latter bound, seed a four-bit register with the last four bits of the cyclic membership word. Reading one period yields a closed walk with the same charge and transition count. A kernel-checked search excludes cost at most ten using capped counters, a decreasing rank and a verified lower bound on the cost of returning to the seed. The private theorem `certificate` checks all sixteen seeds with fuel forty-eight. The graph classification uses that instance through the cyclic-word exclusion.

At $n=10$, the size bounds force $k=5$. A five-set has ten induced edges exactly when it avoids containing both members of any antipodal pair, which forces one member from each of the five pairs.

## Falsifier

An admissible set above the bound, an unlisted set attaining it, or a listed set with fewer edges would falsify the corresponding clause. An admissible size with no attaining set would falsify attainment.

## Evidence

The Lean theorem `classification` gives $e(U)\le4k-10$. For $n=10$, equality holds precisely for antipodal transversals. For $n\ge11$, equality holds precisely for cyclic intervals. The theorem `attains_bound` gives a set attaining $4k-10$ at every admissible size, using the initial interval. Lean uses $n=m+8$ with $m\in\mathbb N$, and the size hypotheses force $n\ge10$. [Graph proof](../D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.lean) · [Cyclic certificate](../D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.lean)

## Triage

Theorem for the specified fourth-power range. Other powers and sizes outside this range are outside the resolution. [Qualified problem #41076](https://github.com/the-omega-institute/trureturing/issues/41076)

## ASSUMED-UNVERIFIED

Exhaustive historical priority is unverified. The literature screen was bounded, and a cited graph-expansion follow-up lacked accessible full text. [Literature scope in #41076](https://github.com/the-omega-institute/trureturing/issues/41076)
