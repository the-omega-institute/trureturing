---
bibkey: francmasdeu2014fundamental
authors: Cameron Franc, Marc Masdeu
year: 2014
title: Computing fundamental domains for the Bruhat-Tits tree for GL2(Qp), p-adic automorphic forms, and the canonical embedding of Shimura curves
doi: 10.1112/S1461157013000235
url: https://arxiv.org/abs/1201.0356
claim: The Bruhat-Tits tree of GL2(Qp) has the homothety classes of lattices in Qp² as vertices, two classes being joined when they have representatives with pΛ₁ ⊊ Λ₂ ⊊ Λ₁, and it is a connected tree in which every vertex has degree p + 1.
strata_touched:
  - D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.LatticeAdj
  - D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.connected_and_dist
license: citation-only
triage: anchor
---

# The Bruhat-Tits tree of GL2(Qp)

## Verified locator

The published version is LMS Journal of Computation and Mathematics 17(1) (2014), pp. 1–23, DOI 10.1112/S1461157013000235. The locators below were read in the preprint [arXiv:1201.0356v4](https://arxiv.org/abs/1201.0356). The page and result numbers of the published version were not compared.

- Section 2.1, pp. 2–3, defines the tree. Its vertices are the homothety classes of Zp-lattices in Qp², and two vertices are joined by an unordered edge when some representatives satisfy pΛ₁ ⊊ Λ₂ ⊊ Λ₁.
- Proposition 2.1, p. 3, states that this graph is a connected tree and that each vertex has degree p + 1.

The standard reference for the tree is Jean-Pierre Serre, *Trees*, Springer (1980), Chapter II, Section 1. That book was not consulted for this note.

## Relation to the D5 statements

`LatticeAdj` uses the same adjacency for the lattices g ℍ(ℤ_p) inside the quaternions over ℚ_p, where g runs through the invertible quaternions. `connected_and_dist` proves for every prime p that the resulting graph is connected and computes distances. For odd p the ring of quaternions over ℚ_p is isomorphic to the ring of 2 × 2 matrices over ℚ_p. It does not prove that the graph has no cycles, that its degrees are p + 1, or that it is isomorphic to the tree of the source.
