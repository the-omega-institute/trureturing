# Exceptional orders for degree-monotone paths

## Abstract

A bounded word criterion gives all exceptional orders for each number of parts.

**Definition 1.1 (Finite classification).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

Fix a natural number r ≥ 2. An order n is exceptional when n ≥ binom(r+1, 2) and there is a finite undirected simple graph on n vertices with a partition into exactly r nonempty independent parts and at least one missing cross-part edge. The graph must have strictly more edges than every complete r-partite graph with distinct positive part sizes summing to n. Each simple path with weakly monotone ambient degrees in either direction may use at most r vertices. Write n = binom(r+1, 2) + rq + s with 0 ≤ s < r. For each s, the specification admits q < 2B + r + 1, where B is the sum of the squares of the staircase benchmark offsets at residue s. It requires bounded part-size offsets and a missing-edge table that admit no forbidden word. The finite set equals the exceptional orders. Its optional maximum is empty when the set is empty and gives its greatest order otherwise.

**Theorem 1.2 (Why the criterion is exact).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

A gap in the distinct-part benchmark bounds the sum of squared part-size offsets and twice the number of missing edges. Name the missing-edge endpoints and give the unnamed vertices in each part one shared symbol. A weakly increasing degree path is a word of weakly decreasing weights. Its named letters are distinct and its unnamed letters fit within the available part sizes. Conversely a candidate word has distinct representatives and lifts to a simple path. The reverse graph construction restores all cross-part edges except the named pairs. At large quotients the strict square budget forces two equal offsets with enough unnamed vertices to form a forbidden alternating word. The remaining finite set then has the stated optional maximum.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders.result`
