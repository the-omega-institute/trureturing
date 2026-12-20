# Automorphisms of a six-cycle with a leaf and of its square

## Abstract

A six-cycle with one leaf refutes both clauses of Conjecture 2.17 about automorphisms of graph squares.

**Definition 1.1 (The two implications in Conjecture 2.17).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.claim` (`✓ std3`).

*Citation.* Saeid Alikhani, Samaneh Soltani (2016). *Distinguishing number and distinguishing index of natural and fractional powers of graphs*. DOI: [10.48550/arXiv.1604.03839](https://doi.org/10.48550/arXiv.1604.03839). URL: <https://arxiv.org/abs/1604.03839>.

*Commentary.*

Clause (i) asserts equality of automorphisms for a connected finite graph when its radius r and diameter d satisfy r < d ≤ 2r − 2. Clause (ii) asserts the same equality for a connected finite bipartite graph with radius greater than two.

The square has the original vertices and joins distinct vertices whose shortest-path distance is at most two. Automorphisms of either graph are viewed as permutations of that common vertex set.

**Theorem 1.2 (One witness refutes both clauses).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/alikhani-soltani-2016-square-automorphisms` (refuted) by `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alikhani-soltani-2016-square-automorphisms","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Saeid Alikhani, Samaneh Soltani (2016). *Distinguishing number and distinguishing index of natural and fractional powers of graphs*. DOI: [10.48550/arXiv.1604.03839](https://doi.org/10.48550/arXiv.1604.03839). URL: <https://arxiv.org/abs/1604.03839>.

*Commentary.*

Take the cycle 0–1–2–3–4–5–0 and attach leaf 6 at 0. The two sides are {0,2,4} and {1,3,5,6}. For each target vertex the certified distance label can decrease by at most one along an edge, and every other vertex has an adjacent vertex whose label is one less. This bounds the length of every Mathlib walk from below and constructs one of the stated length. The eccentricities in vertex order are 3, 3, 3, 4, 3, 3, 4, giving radius 3 and diameter 4.

On the first six vertices, the square omits exactly the three opposite pairs 03, 14, and 25. The permutation (0 1)(3 4) preserves those pairs as a set and preserves the square neighbors {0,1,5} of vertex 6. The same permutation sends the original edge 06 to the nonedge 16. The two independent negations use 3 < 4 ≤ 2·3 − 2 for clause (i) and the bipartition with 3 > 2 for clause (ii).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result`
