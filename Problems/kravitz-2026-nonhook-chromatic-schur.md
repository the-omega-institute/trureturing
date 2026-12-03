---
slug: kravitz-2026-nonhook-chromatic-schur
bibkey: kravitz2026epositive
doi: 10.48550/arXiv.2606.10176
url: https://arxiv.org/abs/2606.10176v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result
---

# Kravitz’s nonhook chromatic Schur coefficient question

## Problem

For every partition λ of n with second part at least two, is there an n-vertex simple graph G whose ordinary chromatic symmetric function has a negative Schur coefficient at λ?
[Section 1.2](https://arxiv.org/html/2606.10176v2#S1.SS2.p3.1)
[Individual-index statement](https://github.com/the-omega-institute/trureturing/issues/38890)

## Motivation

Kaliszewski's hook theorem gives nonnegative coefficients at hook indices for every graph. A witness for each nonhook index gives the complementary classification.
[Hook theorem](https://arxiv.org/abs/1404.7531v4)

## Gap

A test of whether one complete multipartite graph is Schur-positive does not identify a graph with negative coefficient at a prescribed partition. A general coefficient formula still requires a uniform choice of graph and a proof of the resulting sign.
[Complete multipartite graphs](https://arxiv.org/abs/2604.26158)
[General Schur coefficient formula](https://arxiv.org/abs/2001.00181)

## Route

Use a complete multipartite graph whose shores are obtained by transferring one unit from the last row to the first row of a maximal repeated block of parts at least two. When there is no such block, transfer one unit from the second row to the first. Both constructions preserve the number of parts and the total and give positive shores.

At the shore count, a coloring is a bijection between shores and colors. The monomial symmetric polynomial at the shore sizes is multiplied by the product of the factorials of their multiplicities. The Vandermonde coefficient at the partition plus the staircase retains exactly the adjacent transpositions in the transfer interval. Each contributes with negative sign. Zero specialization preserves the coefficient at the zero-padded index in every larger palette.

## Falsifier

A counterexample to the construction would give a nonhook partition for which the prescribed transfer fails to give a connected graph with the same vertex total, or the coefficient at the padded partition differs from the signed multiplicity count. A counterexample to the individual-index assertion would require nonnegativity at some nonhook index for every graph of the corresponding order.

## Evidence

The formal result uses natural partitions, finite simple graphs, and their proper colorings. It computes the named Schur coefficient as minus the length of the transfer interval in adjacent pairs times the product of the factorials of the shore-size multiplicities. The same connected graph gives this coefficient at every finite cutoff at least the partition length.

For the source’s ordinary chromatic symmetric function, set all variables after the first m to zero. A proper coloring then contributes exactly when every color is at most m. The surviving colorings correspond to the Lean `Coloring (Fin m)` by subtracting one from each color label, with identical monomial exponents. This gives the definition of `chromatic G m`, indexed by the same variables.

A homogeneous symmetric function of degree n has a finite Schur expansion indexed by partitions of n. Under specialization to m variables, a Schur function vanishes if its partition has more than m parts. Every other Schur function specializes to the determinant quotient at its partition padded with zeros. The injective map from the polynomial ring to its fraction field preserves this expression. Multiplying by the nonzero Vandermonde and reading the coefficient at the strictly decreasing staircase-shifted index extracts exactly the scalar of that partition. For m at least the length of λ, that scalar is therefore the coefficient of the ordinary chromatic symmetric function. Lean proves coefficient extraction, existence of the integral-scalar expansion in the fraction field, and stability under adding a color. The identification with the ordinary symmetric-function ring uses the standard specialization identities in the argument above. The infinite-variable carrier and polynomial divisibility of each determinant quotient are outside the Lean development.
[Schur coefficient theorem](../Blueprint/D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.md)

## ASSUMED-UNVERIFIED

The identification with the ordinary infinite-variable symmetric-function ring uses standard Schur specialization outside Lean. The scope of the Lean theorem is the family of finite proper-coloring polynomials and its stable coefficient. Independent evaluation and source-bound Reg registration remain pending.

## Triage

The uniform construction answers the individual-index question affirmatively. For a repeated block of length r the multiplier is r − 1, and for the initial two-row transfer it is one. Together with the hook theorem it characterizes the indices that are nonnegative for every graph.
