---
slug: athanasiadis-chapoton-2026-conjecture-42
bibkey: athanasiadischapoton2026preorders
doi: 10.48550/arXiv.2605.26916
url: https://arxiv.org/abs/2605.26916v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality.matrix_duality
---

# Athanasiadis–Chapoton Conjecture 4.2

## Problem

> Conjecture 4.2. The matrix ∇τ is the transpose of ∇τ∗ for every preorder τ.

Here ∇τ∗ denotes the matrix indexed by the opposite preorder τ*. For every preorder τ on a finite nonempty set E and all k, ℓ ≥ 0, the number of weak coordinatewise k-multichains in the lattice points of ℓQτ equals the number of weak ℓ-multichains in the lattice points of kQτ*. Each element of E has its own coordinate, including distinct elements equivalent in the preorder. [arXiv:2605.26916v1, Eq. (2), §2.2 and §4.2, printed p. 11](https://arxiv.org/pdf/2605.26916v1#page=11)

## Motivation

Theorem 1.5 gives scalar Ehrhart–zeta duality. Proposition 4.3 establishes the matrix conjecture for chain preorders. The matrix equality compares all pairs of indices at once, for arbitrary preorders. [Athanasiadis–Chapoton v1](https://arxiv.org/pdf/2605.26916v1)

## Gap

The general case needs a correspondence between both entries and opposite sides of the same bipartite graph. It must preserve labeled coordinates and allow either index to be zero.

## Route

Successive differences identify multichains with nonnegative increments, with inverse given by partial sums. In the graph with ℓ left and k right copies of E, an ordinary left copy of e is adjacent to an ordinary right copy of f exactly when e precedes f. Taking downward closures gives the Hall bounds from the ideal bounds. Taking all copies of each ideal gives the reverse implication. The two universal vertices supply the slack coordinates. Reversing the preorder and interchanging k and ℓ transposes this graph.

Postnikov's Proposition 6.3 and Corollary 11.8 identify the two trimmed lattice-point counts with equal cardinalities. Theorem 12.9 reads degree minus one on either side from a common tree. Lean uses an integral transportation argument. On transposing a tree, the swapped fundamental cycle and the new fundamental cycle agree off the tree and have zero balance. Their difference is a zero-balance flow on a forest and vanishes. Transporting the edge order therefore preserves the cycle test. The two degree bijections then give the required counts. [Postnikov, versioned preprint](https://arxiv.org/pdf/math/0507163v1) · [Journal record](https://doi.org/10.1093/imrn/rnn153)

## Falsifier

A finite nonempty preorder and a pair of nonnegative indices giving unequal counts would refute the conjecture. A failure of either inverse, the ideal-to-neighborhood capacity comparison, or preservation of the cycle test under the transported order would invalidate the corresponding proof step.

## Evidence

The Lean endpoint quantifies over every finite type with a preorder and over both natural indices. Natural coordinates with scaled ideal bounds represent the lattice points of the literal dilation, including zero dilation. This correspondence preserves the coordinate order. The full-set cap makes the point set finite. The Lean equality also holds on the empty set. [Lean theorem](../D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality.lean) · [Preregistration #39310](https://github.com/the-omega-institute/trureturing/issues/39310) · [Transportation obligations](https://github.com/the-omega-institute/omegamath/issues/111)

## Triage

The count is one at zero chain length, at zero dilation, and on the empty ground set. The cloned graph construction also preserves the distinct coordinates of preorder-equivalent elements. With per-element multiplicities, the same neighborhood argument replaces the ordinary ideal size multiplied by ℓ with the sum of its left multiplicities. The displayed Lean endpoint uses uniform multiplicities.

## ASSUMED-UNVERIFIED

The bounded source search found no earlier explicit deduction of the full preorder conclusion. Historical priority, complete forward-citation coverage and the timing of any private probe remain unverified.
