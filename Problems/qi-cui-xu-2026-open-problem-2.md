---
slug: qi-cui-xu-2026-open-problem-2
bibkey: qicuixu2026weaklimitedzarankiewicz
doi: 10.3390/math14173052
url: https://arxiv.org/abs/2607.07071v4
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/QiCuiXuLongCycles.result
---

# Qi–Cui–Xu §9 Open Problem 2

## Problem

> Could longer cycles also be allowed while preserving irreducibility?

[Journal §9, Open Problem 2, p. 19](https://doi.org/10.3390/math14173052) · [arXiv v4](https://arxiv.org/abs/2607.07071v4) · [Preregistration #29171](https://github.com/the-omega-institute/trureturing/issues/29171)

## Motivation

The journal’s Theorem 1 gives an irreducibility criterion for general
augmented bipartite graphs. W2 requires acyclicity of the dependency
graph after contracting complementary pairs. The paper asks whether
irreducibility can coexist with a longer cycle.

## Gap

For each integer $k\ge3$, seek a simple augmented $m\times n$ bipartite
graph with $m\ge n\ge2$, a nonempty one-edge set, avoidance of W1, W2′
and W3, no complementary pair, and a directed $k$-cycle. The real
bilinear SOS rank must equal the displayed edge count. The journal’s
Definitions 1–4 specify occupied opposite cells, contraction and the
cross-cells in W3. Limitedness adds the separate equality
$|E_1|=z(m,n)$.

## Route

Use $m=k+1$ and $n=2$. Place a one-edge in the first column of the last
row. For each of the first $k$ rows, join its first-column cell to the
second-column cell of its cyclic successor. The predecessor and
successor supply the two opposite cells. They are distinct, so each
edge belongs to a singleton contraction block. Every pair involving a
two-edge shares a column. At $y=(1,0)$, the form is the sum of the
$k+1$ row-coordinate squares. Any real bilinear SOS of length $r$
therefore induces an injective linear map from $\mathbb R^{k+1}$ to
$\mathbb R^r$. The displayed $k+1$ squares attain the lower bound.

## Falsifier

For the proposed family, any $k\ge3$ with a missing dependency arc, a
complementary pair, a failure of simplicity or avoidance of W1, W2′ or
W3, or a real bilinear representation with fewer than $k+1$ squares
would invalidate that witness. A refutation of the quantified claim
would require a length $k\ge3$ for which no configuration satisfies its
conditions.

## Evidence

`D5/S3/QuadraticForms/QiCuiXuLongCycles.result` proves existence for
every $k\ge3$. The lower bound quantifies over arbitrary real bilinear
maps. `cyclic_violates_W2` proves that the cyclic witness violates W2 exactly at lengths at least
three.

## Triage

First-tier external problem. The quantified witness family answers the
existence question. The column specialization supplies the rank
mechanism. The supplemental theorem
`two_columns_W2prime_iff_same_column` gives a separate obstruction.
`limited_row_nonempty` proves that maximal cardinality supplies the endpoint row incidences. With two columns,
simplicity would force both opposite cells of a nondegenerate two-edge
to belong to that set, triggering W2′. A simple limited witness that
avoids W2′ and has a dependency cycle therefore needs at least three
columns. Existence of such a limited witness remains open here.
Problem 3 asks for an irreducible example violating W2′ or W3 that
also improves a lower bound for $\mathrm{BSR}(m,n)$.

## ASSUMED-UNVERIFIED

The bounded literature search found no earlier independent public
result matching the all-length claim. The public preregistration
already gives the construction and proof outline. The closest two-column
construction located is an open path with two empty end cells. The
earlier $2\times2$ irreducible example in Remark 2.3 has a single
two-edge. Literature completeness and independent priority remain
unverified. [Preregistration #29171](https://github.com/the-omega-institute/trureturing/issues/29171) · [Open path, §4.1](https://arxiv.org/abs/2610.05442) · [Earlier example, Remark 2.3](https://arxiv.org/abs/2603.04912v4)
