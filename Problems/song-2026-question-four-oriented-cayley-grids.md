---
slug: song-2026-question-four-oriented-cayley-grids
bibkey: song2026mixedtransfer
doi: 10.48550/arXiv.2610.08333
url: https://arxiv.org/abs/2610.08333v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.question4_cayley_classification
---

# The connected oriented Cayley branch of Song Question 4

## Problem

Given a finite subset Λ of ℝ/ℤ containing zero and satisfying the
pairwise rational cosine condition in Theorem 1.1(iv), which Λ occur as
the complete normalized transfer-time set of a connected oriented
Cayley graph? The source also asks about connected regular mixed graphs.
That branch lies outside this dossier.
[Question 4](https://arxiv.org/html/2610.08333v1#Thmquestion4) ·
[Condition (iv)](https://arxiv.org/html/2610.08333v1#S1.I1.i4) ·
[Issue #42710](https://github.com/the-omega-institute/trureturing/issues/42710)

For a finite group G with an inverse-disjoint set S of connections,
put an arc x → xs for each s ∈ S. Use the actual signed adjacency
Aₓᵧ = 1_S(x⁻¹y) − 1_S(y⁻¹x), H = iA, and U(t) = exp(−itH).
The underlying undirected graph is connected. A source u has at least
two supported eigenvalues of H and a least positive return time T.
Here return permits a unit complex phase. The normalization takes
all residues t/T for which U(t)eᵤ = γeᵥ for some v and |γ| = 1.
[Song’s conventions](https://arxiv.org/html/2610.08333v1#S2)

## Motivation

The general realization in Theorem 1.1 does not guarantee Cayley structure.
Song's Cayley restriction identifies the only candidate sets as the
cyclic grids of orders 1, 2, 3, 4 and 6.
[Published restriction](https://arxiv.org/html/2610.08333v1#S8.p4)

## Gap

The five candidate grids need connected oriented Cayley realizations.
A transfer at a single positive time alone gives no exclusion of
additional normalized times. A valid witness supplies the complete
transfer-time set at its least positive return.

## Route

Left translations commute with the walk. Column sums force phase +1,
and the transfer u → v determines the walk as the row shift by v⁻¹u.
Modulo the least return period the transfer subgroup is finite through
its bijection with the complete class. The order h gives the grid
(1/h)ℤ/ℤ, and the rational cosine condition at 0 and 1/h gives the
restriction by Niven's theorem. Integer Chebyshev polynomials establish
condition (iv) for every pair of residues on each candidate grid.

| Grid order | Graph | Transfer spacing | Least positive return |
| --- | --- | --- | --- |
| 1 | Directed six-cycle | 2π/√3 | 2π/√3 |
| 2 | Directed four-cycle | π/2 | π |
| 3 | Directed triangle | 2π/(3√3) | 2π/√3 |
| 4 | Cay(ℤ/8, {1,2,5}) | π/4 | π |
| 6 | Nonabelian product in Witness | π/(6√3) | π/√3 |

Cyclic Fourier modes give the exact transfer times, destinations and phase
for the first four witnesses. For the nonabelian product a character of
the first ternary coordinate restricts transfer times to integer
multiples of π/(6√3). At that spacing the existing shift has order six,
so its powers give all destinations and the least positive return.
[Existing product witness](../Blueprint/D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.md)

## Falsifier

For a candidate witness, a transfer outside its lattice, a failure of the
column equality at a listed transfer or a positive return below the stated
period would reject that witness. The proof tests the actual unweighted
adjacency and every real time.

## Evidence

SongQuestion4.question4_cayley_classification gives the equivalence for
every Λ, with the full Question 4 input and the exact realization
predicate on the left. The realization predicate existentially
quantifies over finite groups and imposes no abelian or normality
condition.
[Classification](../Blueprint/D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.md) ·
[Source note](../Library/QuantumRouting/song2026mixedtransfer.md)

### Verified locator

ArXiv:2610.08333v1, Section 8, Question 4.

> Which finite sets Λ ⊂ ℝ/ℤ containing zero and satisfying condition (iv) of Theorem 1.1 can be realized by connected regular mixed graphs? Which can be realized by connected oriented Cayley graphs?

[Published question](https://arxiv.org/html/2610.08333v1#Thmquestion4) ·
[ArXiv v1](https://arxiv.org/abs/2610.08333v1) ·
[DOI 10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333)

## Triage

The connected oriented Cayley branch has exactly the five displayed
grids. The connected regular mixed-graph branch is a separate question.

## ASSUMED-UNVERIFIED

The cited source and preregistration identify the Cayley classification question. Universal literature priority is outside the evidence here.
