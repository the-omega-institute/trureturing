---
bibkey: salvatimanni2026halfintegraltheta
authors: Riccardo Salvati Manni
year: 2026
title: Theta Series with Half-integral Characteristics
doi: null
url: https://arxiv.org/abs/2610.06323v1
claim: Remark 8.2 asks whether a nonzero odd trace forces same-degree independence, and whether a zero trace forces individual vanishing.
strata_touched:
  - D5/S3/VertexAlgebra/Characters/LatticeDiscriminantTheta
license: citation-only
triage: anchor
---

# Odd-characteristic theta series

Both implications in Remark 8.2 have counterexamples. For the
rank-16 lattice $(D_8\oplus D_8)^+$, the genus-four neighbor difference
$D_4$ is nonzero and each of the 120 odd-characteristic series equals
$D_4/15$. The minimum squared norm of the dual of the common even
sublattice is two. This bounds the Fourier support of all level-two
translates. Taking the norm to full level and applying the optimal
genus-four slope gives the one-dimensional span. The lower-genus
slope bounds also give individual vanishing through genus three.
[Slope and norm theorems](https://arxiv.org/html/0811.2259v2#S4)
[Genus-four proof](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7296531637)

An explicit rank-56 lattice from binary codes has isometric even
neighbors with distinct marked coefficients. Its trace vanishes in
every genus and its odd-characteristic series are nonzero from
genus 56 onward. The exact certificate distinguishes the two
index-two marks in the even neighbors. Lean formalization remains
open for both constructions.
[Rank-56 proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/993)

For ranks eight and sixteen, zero odd trace in any genus forces
vanishing of every odd-characteristic series in that genus.
For isometric even neighbors, the root count of the common even
sublattice identifies the orbit of its index-two mark in either
lattice. A mark-preserving isometry exchanges the neighbors.
For different even neighbors in rank sixteen, the common root
count identifies $(D_8\oplus D_8)^+$. Its odd series vanish
through genus three and its trace is nonzero in every larger
genus. This gives rank twenty-four as a lower bound for a
counterexample to the zero-trace implication.
[Low-rank proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7298756977)
