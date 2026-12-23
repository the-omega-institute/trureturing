---
slug: op-cazenave2611-rank-radius
bibkey: cazenave2026spectralgraphconjecturesv2
doi: null
url: https://arxiv.org/html/2611.03879v2#S2.T1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result
---

# The Laplacian rank–radius inequality

## Problem

Tristan Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*,
arXiv:2611.03879v2, Table 1, row 38, gives the inequality
$\operatorname{rk}(L)\le\lambda_1^{2+\mathrm{rad}}$ for simple undirected connected graphs with at least two
vertices. The preregistration identifies it as companion entry 2547129.
[Table 1 row](https://arxiv.org/html/2611.03879v2#S2.T1.4.39) · [Source note](../Library/LinearAlgebra/cazenave2026spectralgraphconjecturesv2.md) · [Preregistration #43319](https://github.com/the-omega-institute/trureturing/issues/43319)

### Statement echo

| Source clause | Lean clause |
| --- | --- |
| Every finite graph with at least two vertices | Every `n : ℕ` and vertex type `Fin (n + 2)` |
| Simple, undirected, connected | `G : SimpleGraph (Fin (n + 2))`, `G.Connected` |
| Finite representation of adjacency | `[DecidableRel G.Adj]` |
| Largest algebraic adjacency eigenvalue | `CazenaveRandicSpectralBound.adjEig G 0` |
| Graph radius | `G.radius.toNat`. The radius is finite on this domain |
| Left-hand side | `(lapRank G : ℝ)` |
| Proposed bound | `(adjEig G 0) ^ (2 + G.radius.toNat)` |
| Refutation | `result : ¬ claim` |

## Motivation

The number of vertices and leaf edges in a regular rooted tree grows by a
factor of 27 per full level. The positive weighted adjacency equation lets us
compute the largest eigenvalue and compare the predicted bound at radius four
with these counts.

## Gap

The bounded literature screen recorded in #43319 reports no published
settlement in the sources inspected by companion identifier. The two
v2 rows were checked against the saved arXiv HTML.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/43319)

## Route

The vertex set consists of words of length at most four over Fin 27, with each nonempty word joined to its parent. Relabel the 551881 vertices by Fin (551879 + 2). The root reaches every vertex in at most four steps. For the root, choose any depth-four leaf. For a nonroot vertex, choose a depth-four leaf in a different first-letter branch. Signed depth changes by at most one along an edge and gives distance at least four to the chosen leaf. The positive depth weights (729, 243, 54, 9, 1) satisfy the adjacency eigenvector equation with eigenvalue 9. Comparing any eigenvector at a coordinate maximizing its absolute ratio to these weights bounds the absolute value of its eigenvalue by 9.

The real rank of the ordinary Laplacian is 551880. Connectedness makes its kernel one-dimensional, and rank–nullity gives the rank. The proposed upper bound is 9⁶ = 531441.

## Falsifier

The universal inequality fails on the same labeled tree used for both rows.

$$
\operatorname{rk}_{\mathbb R}(D-A)=551{,}880>9^6=531{,}441.
$$

## Evidence

The designated `result` proves the literal negation of `claim : Prop`. The
axiom closure of the result consists of `propext`, `Classical.choice` and
`Quot.sound`. Its certified-refutation header specifies the §3.9 exemption
for that theorem. The shared `finTree_properties` theorem is subject to
§3.9. The downstream reader validated its four-slot Reg registration. The
residual question in that registration remains open.
[Reg source](../Reg/D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.lean)
[Lean source](../D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.scribe.cs)

## Triage

Lean proves the refutation. This finite connected tree refutes row 38 even under the
restriction to trees. The argument tests the original exponent at radius
four. Bounds with a different exponent and restrictions that exclude this
tree remain separate questions.

## ASSUMED-UNVERIFIED

Absence of a prior settlement outside the bounded literature screen in #43319 remains unverified.
