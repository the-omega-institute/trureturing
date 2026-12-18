---
slug: guterman-saha-2026-seidel-energy-maximum
bibkey: gutermansaha2026seidel
doi: 10.48550/arXiv.2606.17828
url: https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result
---

# Guterman–Saha Question 5.1 on maximal p-Seidel energy

## Problem

Guterman and Saha, *Extremal problems on the p-Seidel energy of graphs*,
arXiv:2606.17828v2, §5, Question 5.1, printed page 25, ask:

> Let p > 2. Characterize the graphs that maximize the p-Seidel energy among all graphs with fixed order n.

The paper uses finite undirected simple graphs with at least one edge. For
the real symmetric Seidel matrix S = J − I − 2A, the p-energy is the sum
of |λ| to the power p over the eigenvalues, with algebraic multiplicity.
[Primary source](https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1)

## Motivation

The special regular cases in the paper require p ≥ 3. Real exponents
between two and three are also part of Question 5.1, so any proof using
a third derivative must account for the endpoint at zero.

## Gap

The fixed-order problem requires a sharp attainable bound for every
real p > 2 and both directions of a complete characterization. The
admissible spectral constraints and the graph realizability of an
equality spectrum are separate mathematical obligations.

## Route

The first absolute moment is at least 2(n−1), by the inequality
conjectured by Haemers and proved by Akbari and coauthors. The Lean
proof uses the positive and negative spectral parts and Einollahzadeh's
hollow-matrix trace-norm inequality. The second moment is n(n−1).
Together the two moments bound each absolute eigenvalue by n−1.
Strict Hermite interpolation between 1 and n−1 forces the equality
spectrum to use these nodes.
Order two follows from the second moment and the coordinate cap.
Equality in the absolute-coordinate argument recovers the signed
switching form, and diagonal similarity proves the converse.
[Haemers inequality](https://arxiv.org/pdf/1901.06692v1#page=2) · [Trace norm](https://arxiv.org/pdf/2309.14958v2#page=5)

## Falsifier

A real exponent p > 2, an order n ≥ 2 and a graph with energy greater
than (n−1)^p + n−1 would falsify the bound. Equality outside the two
partition families, or a member of either family with different
energy, would falsify the characterization.

## Evidence

The settling declaration is
`D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.result`.
It gives the bound, both equality equivalences and attainment by the
complete graph. Its Scribe attaches the Proved resolution claim for this
dossier. The paper's question and the full target are recorded in [#45576](https://github.com/the-omega-institute/trureturing/issues/45576).

The four-slot registration and current binding evidence are tracked in
[#45581](https://github.com/the-omega-institute/trureturing/issues/45581).

## ASSUMED-UNVERIFIED

Worldwide priority for the complete fixed-order characterization remains
unverified. The preregistration records a bounded search of arXiv,
inspected related and citing papers, Crossref title and author results,
and repository sources and issues. Those searches found no prior complete
answer for every real p > 2. The OpenAlex citation-detail query was
rate-limited. [Search scope](https://github.com/the-omega-institute/trureturing/issues/45576)

## Triage

Proved in Lean for every real p > 2 and every n ≥ 2. The maximum is
(n−1)^p + n−1. Equality holds exactly for complete bipartite graphs
and disjoint unions of two cliques, with possibly empty parts. For the
paper's domain, retain the graphs in those families with an edge.
The complete graph belongs to that domain and attains the maximum.
