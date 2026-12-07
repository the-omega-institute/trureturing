---
slug: mohan-tamon-xu-zhan-laplacian-laziness-double-star
bibkey: mohan2026laziness
doi: 10.48550/arXiv.2608.20739
url: https://arxiv.org/abs/2608.20739v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result
---

# The double-star maximum for co-connected Laplacian laziness

## Problem

Mohan, Tamon, Xu and Zhan ask in Section 8(i) of arXiv:2608.20739v1 whether
DS(n-3,1) is the laziest connected graph on n vertices whose complement
is connected. The quantified assertion covers every n >= 4 and every
simple graph satisfying the two connectivity hypotheses.

## Motivation

The diagonal of the average mixing matrix records long-run return
probabilities. The claim compares their unnormalized sum for different
graphs of fixed order.

## Gap

The tree extremum in the paper applies to trees. Question (i) includes
graphs with cycles. Question (ii) asks a separate minimization question outside the scope of this refutation.

## Route

Use the orthogonal projectors of the actual graph Laplacian D-A. A
bivariate polynomial takes a fixed nonzero value on equal eigenvalues
and vanishes on every unequal pair of eigenvalues. Evaluating its
coefficients against the diagonal Laplacian powers gives the scaled trace.
In a repeated eigenspace this sum includes all pairs of eigenbasis vectors.

## Falsifier

Take fourteen independent vertices adjacent to both a and c.
On the five other vertices a,c,u,v,w, give the graph exactly the
edges ac, au, cu, uv, cw. Both the graph and its complement are connected.

## Evidence

Theorem 5.2 (PDF p. 15) gives the comparison trace 6685885/415568 for
DS(16,1). The integer certificate independently reproduces that value and
gives laziness 47862967811734962/2972595206392903 for the witness. Their
difference is 44011374218449901/3421926439696082864 > 0. The formal target
and its original source are recorded in
[issue #13090](https://github.com/the-omega-institute/trureturing/issues/13090).

## Triage

A twin and the two adjacent centres form a triangle, placing the witness
outside the class of non-star trees. Theorem 6.25 (PDF p. 41) still gives
the maximum on non-star trees, with equality only for DS(n-3,1).

Lean refutes the full Section 8(i) assertion using the fixed nineteen-vertex
witness. Issue #13090 records the independently reviewed ordinary proof
for the family $X_m$ for every $m \ge 14$. That family proof is outside the
scope of the module.

## ASSUMED-UNVERIFIED

The least counterexample order and the global maximizers among connected
graphs with connected complements are undetermined here.
