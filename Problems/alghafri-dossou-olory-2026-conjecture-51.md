---
slug: alghafri-dossou-olory-2026-conjecture-51
bibkey: alghafridossouolory2026connectedsets
doi: null
url: https://arxiv.org/abs/2612.00029v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.exists_stOrder
---

# Alghafri–Dossou-Olory Conjecture 51

## Problem

Ahmed Alghafri and Audace A. V. Dossou-Olory pose Conjecture 51 in §8.3,
“Blocks with more roots,” of *Graphs with a given number of cut vertices
and the fewest connected induced subgraphs*. For a finite simple 2-connected
graph \(B\) of order \(k\) and every marked set \(S\subseteq V(B)\) of size
\(\ell\ge 1\), the conjecture asserts

$$
N(B)_S \ge 1 + \mu_\ell(k-\ell),\qquad
\mu_\ell(m) =
\min_{\substack{g_1,\ldots,g_\ell\ge 0\\ \sum_i g_i=m}}
\sum_{i=1}^{\ell}\binom{g_i+1}{2}.
$$

The count \(N(B)_S\) is the number of vertex subsets containing \(S\)
whose induced graph is connected. The gap sizes in the minimum are natural numbers.
[Version 1, Conjecture 51](https://arxiv.org/html/2612.00029v1#Thmtheorem51)

## Motivation

The paper obtains the right-hand side by choosing marks with balanced
gaps on a cycle. Conjecture 51 would supply the corresponding bound
for every 2-connected block in its block-counting argument. The full
statement was preregistered as a Tier 1 problem before any computational
or Lean probe. [Preregistration #38222](https://github.com/the-omega-institute/trureturing/issues/38222)

## Gap

Lemma 52 proves the inequality when at least half the vertices are marked,
when all marks lie on a common cycle, or when the graph has at most nine
vertices. The arXiv and Crossref searches recorded in the preregistration
found no full settlement in their searched scope. [Version 1, §8.3](https://arxiv.org/html/2612.00029v1#S8.SS3)

## Route

Choose a marked vertex \(s\) and an adjacent vertex \(t\). Start the
st-order with the edge \(st\). Single-vertex deletion connectivity gives
two distinct attachments of any unnumbered component to numbered vertices.
Insert an ear between the attachments, preserving an earlier neighbor
for every vertex other than \(s\) and a later neighbor for every vertex
other than \(t\). Induct on the number of unnumbered vertices.

In the spanning order, assign every unmarked vertex to its most recent
marked predecessor. Each unordered pair in one gap, allowing equal
endpoints, specifies a closed interval to delete. The surviving prefix
attaches to \(s\), and a surviving suffix attaches to \(t\). The edge
\(st\) joins both surviving pieces when both are present. Distinct
intervals have distinct complements, and the full vertex set supplies
one further connected marked superset. The gap sizes sum to \(k-\ell\),
so their triangular cost is at least \(\mu_\ell(k-\ell)\).

## Falsifier

A finite simple 2-connected graph of order \(k\) and a nonempty marked
set \(S\) for which the actual induced connected-set count is below
\(1+\mu_{|S|}(k-|S|)\) would falsify the published assertion.

## Evidence

The Lean endpoint `MarkedConnected.conjecture51` quantifies over all
finite vertex types, simple graphs of order at least three that are
connected and stay connected after each vertex deletion, and all nonempty
marked sets. `exists_stOrder` constructs the spanning order.
`markedCount_of_stOrder` proves the interval injection using the order
and the presence of its source among the marks. The natural infimum in
`gapMinimum` is the minimum over a nonempty cost set for positive
\(\ell\). The three public declarations use `propext`,
`Classical.choice`, and `Quot.sound`.

The three source-bound Reg audits remain open under §3.9.
[Audit issue #39108](https://github.com/the-omega-institute/trureturing/issues/39108)

## Triage

The Lean theorem proves Conjecture 51 for its full 2-connected domain.
The st-order counting theorem isolates the sufficient order structure
and requires no separate connectedness hypothesis. Section 8.3's
conditional use of the conjecture to bound a block containing at
least two roots can use this theorem. The paper's separate comparison
of the resulting block factor with the proposed extremal construction
remains open here. [Version 1, §8.3](https://arxiv.org/html/2612.00029v1#S8.SS3)

## ASSUMED-UNVERIFIED

Forward-citation coverage and worldwide priority remain unverified.
