# Shared neighbors force a large monochromatic induced subgraph

## Abstract

A family of bipartite graphs has odd order and forces an induced subgraph with more than half the order in edges, all of one color, for every coloring of the edges with two colors.

**Definition 1.1 (The induced edge set).**

Lean statement: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.edgesInside`

*Formalization.* `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.edgesInside` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Vertices are the integers from zero through n minus one. Given a finite set E of ordered pairs and a vertex set S, keep exactly the pairs in E with both endpoints in S. An isolated vertex of S contributes no edges.

**Definition 1.2 (Two colors on induced subgraphs).**

Lean statement: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the finite-set encoding of the question posed by domotorp on MathOverflow, question 330734 (2019), using the statement of Lean4Human B7C7 at revision 072959b615d95b3b44f48a896c81bd726c151987. For each positive integer m and each graph on 2m−1 vertices, can one color its edges with two colors so that every induced subgraph containing at least m edges has two differently colored edges?

The smaller endpoint must come first. This both excludes loops and represents each possible edge exactly once. A Boolean function on all pairs colors the edges. Its values on nonedges are immaterial. The same function is required to work for every vertex set.

**Theorem 1.3 (Incompatible tests on a family of stars).**

Lean statement: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The answer is negative. Use N disjoint stars with k leaves each. For every position j add a group of t new vertices adjacent to the jth leaf in each star. There are no further edges. Label all leaves before the centers and external groups. Each edge is specified by a star, a leaf position and either its center or an index in the corresponding group.

Choose an even integer r at least 1000 plus 1000 times exp(5000). Put k = r², t = 100k + 2 and N = 100kt + 1. The order n = N(k+1) + kt is odd, so m = (n+1)/2 is an integer. Under a putative valid coloring every induced subgraph whose edges have a single color has at most m−1 edges.

Write a sign on each external edge, positive one for agreement with the edge from its leaf to its center and negative one otherwise. For star i let D_i be the sum over positions of the squared mean signs. First select the same two indices in every external group, omit all centers and keep leaves whose two selected edges both have the test color. Count zero if the indices coincide. For either test color at most n/2 edges remain. Averaging their combined counts over ordered index pairs gives Nk plus the sum of the D_i minus 2Nk/t. Consequently the sum of the D_i is at most 11N/10.

Now select one index independently in each group. For each test color and each star one can either omit the center and keep all leaves with that external color, or include the center and keep only leaves with both edges of that color. Over both colors the better choices contribute at least k plus the positive part of the sum of the k signs. Thus the total mean positive part over the N stars is at most N + kt.

For a star with D_i at most two let S be its random sign sum and put u = 16/r. Factoring the exponential moments over all functions from positions to indices gives an average of exp(uS) at least exp(3) and an average of exp(2uS) at most exp(5000). For the first estimate, each mean sign h contributes a factor at least exp(uh + 3u²/16 − 4u²h²). The absolute value of the sum of the means is bounded by 2r by Cauchy–Schwarz. Split exp(uS) at uS equal to 1 and 5000. The three ranges are bounded by exp(1), exp(5000) times u times the positive part of S, and exp(2uS) divided by exp(5000). This forces the average positive part to be at least ten.

For every star its average positive part plus five times D_i is therefore at least ten, including the case D_i greater than two. Summing would imply 10N at most N + kt + 11N/2, contrary to 100kt at most N. This proof uses exponential moments in place of the binomial computation in the earlier written construction on Lean4Human B7C7, issue 2, comment 7964553638.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.edgesInside`
- Truth anchor: `D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.result`
