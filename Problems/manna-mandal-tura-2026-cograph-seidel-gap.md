---
slug: manna-mandal-tura-2026-cograph-seidel-gap
bibkey: mannamandaltura2026cographseidelgap
doi: null
url: https://arxiv.org/pdf/2611.06981v1#page=23
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation.cGraph
---

# Closed Seidel interval for C-graphs

## Problem

Pallabi Manna, Santanu Mandal and Fernando C. Tura pose the following clause
in Open Problem 14.5 of *The Spectral Theory of Cographs: A Survey, Organized
by Graph Matrix* (2026), arXiv:2611.06981v1, printed p. 23. This is the
interval clause of Open Problem 14.5 (Seidel).

> Extend the interval (−1, 1) of Theorem 8.1 for C-graphs, in the manner of Theorem 3.17 for the adjacency matrix

For every nonempty list of positive block sizes of sum at least two, form the
C-graph by Definition 2.3. For every real eigenvalue of the Seidel matrix
J − I − 2A in the closed interval [−√2, √2], that eigenvalue is −1 or 1.
The domain includes either parity of the list length and the edgeless graph
from a single block of size at least two. For every ε > 0, there is a
k ≥ 2 such that the C-graph with 2k singleton blocks has both eigenvalues
μ and −μ for some √2 < μ < √2 + ε. [Fixed statement](https://arxiv.org/pdf/2611.06981v1#page=23) ·
[Registered formulation](https://github.com/the-omega-institute/trureturing/issues/35869)

## Motivation

Theorem 8.1 excludes (−1, 1) in all cographs of order at least two. The
larger interval isolates the possible local modes at ±1 from every other
Seidel eigenvalue in the C-graph family. [Theorem 8.1](https://arxiv.org/pdf/2611.06981v1#page=16)

## Gap

Li, Wang and Brunetti prove the cograph gap around zero. The threshold-graph
interval and its corrigendum concern an overlapping class. Mandal and
Mehatari's construction gives the C-graph block pattern. The literature
screen found no settlement with the full positive-block domain and both
length parities. [General cographs](https://doi.org/10.1016/j.laa.2024.05.022) ·
[Threshold graphs](https://doi.org/10.1016/j.amc.2022.127177) ·
[Corrigendum](https://doi.org/10.1016/j.amc.2022.127820) ·
[C-graph construction](https://arxiv.org/pdf/2212.07319v2#page=2)

## Route

Two successive complement-and-union steps give paired block equations.
Write X and Y for the cumulative sums of eigenvector coordinates in clique
and independent blocks, respectively. If W is the difference of their final
totals, the state (W − 2X, W + 2Y) starts at (W, W) and ends with coordinate
sum zero. The matrix row equations give first w′ = w − av and then v′ = v + bw′,
with a = 2p/(λ−1+2p) and b = 2q/(λ+1−2q). Nonzero eigenvectors with λ ≠ ±1
give W ≠ 0 throughout the tested interval.

For 0 ≤ λ < 1 the ratio w/v after each full pair belongs to (−1, 0).
Above 1 put t = λ−1. The inequality t²+2t ≤ 1 gives strict propagation below
t, and every negative ratio after a full pair lies strictly below −t/(t+2).
An initial empty clique describes odd list length. Reversing the transfer
and sending (w, v) to (v, −w) swaps the block sizes and changes the spectral
sign. For λ < 0 the ratio estimates apply to the reversed states at −λ.
This moves the empty clique to a terminal empty independent block.
Both padded boundaries exclude the required zero terminal sum. A single
remaining block uses the order lower bound directly.

For 2k singleton blocks, the transfer has determinant one and trace
2 − 4/(λ² − 1). The terminal sums satisfy the corresponding second-order
recurrence with initial values 2, 2. Substituting
λ = √(1 + cos(π/(2k−1))⁻²) makes the trace 2 cos θ for
θ = π − 2π/(2k−1). The sequence is
2 cos((j−1/2)θ)/cos(θ/2) and vanishes at j = k. The two block sums at
each step reconstruct actual singleton coordinates. Reversing the
transfer gives the opposite eigenvalue on the same graph. The witness
values tend to √2 from above.

## Falsifier

A positive-block C-graph of order at least two with a real Seidel eigenvalue
in [−√2, √2] different from ±1 would falsify the claimed exclusion.
A strictly larger uniform bound on either sign would contradict the
corresponding singleton witness sequence.

## Evidence

The Lean statement uses the native C-graph recurrence on the nested sum of
finite block vertex types. Its spectrum is the Mathlib real matrix spectrum
of the literal all-ones matrix minus the identity minus twice the adjacency
matrix. The two endpoints are included in the exclusion. The scalar
`CographSeidelTransfer.singleton_near_edge` theorem supplies the terminal
states. The `sharp` theorem uses them to construct both eigenvalues on each
witness graph for every positive tolerance.

## Triage

- **Published.** Niu and Wang show that the open interval (−1, 1) is optimal
  for general cographs. [Theorem 8.2(c) of the survey](https://arxiv.org/pdf/2611.06981v1#page=16)

### What the settlement shows

- **Proved.** The closed interval [−√2, √2] extends the exclusion in
  Theorem 8.1 for positive-block C-graphs of order at least two, allowing
  the local modes at ±1. At order one the Seidel matrix is [0].
  `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.result`
- **Proved.** Moving either endpoint outward admits a nontrivial
  eigenvalue in this C-graph family.
  `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.sharp`
- **Open.** Spectral determination for the Seidel matrix of cographs
  remains open in this settlement. [Open Problem 14.5](https://arxiv.org/pdf/2611.06981v1#page=23)

## ASSUMED-UNVERIFIED

The threshold interval paper, corrigendum, and threshold matrix-space paper
were checked through accessible bibliographic records or abstracts.
Priority beyond the screened sources remains unverified.
