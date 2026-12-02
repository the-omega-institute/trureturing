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

The integer identities give laziness 47862967811734962/2972595206392903
for the witness and 6685885/415568 for DS(16,1). Their difference
is 44011374218449901/3421926439696082864 > 0. The formal target and its
original source are recorded in [issue #13090](https://github.com/the-omega-institute/trureturing/issues/13090).

## Triage

A strict witness at one order refutes the universal maximum. The target
is the negation of the full Section 8(i) assertion.

## ASSUMED-UNVERIFIED

The least counterexample order over all graphs is undetermined here.
