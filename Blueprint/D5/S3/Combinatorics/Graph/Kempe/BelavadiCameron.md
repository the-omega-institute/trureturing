# Belavadi–Cameron Question 1 for induced-C₄-free graphs

## Abstract

Belavadi and Cameron's C4-free branch has counterexamples for every palette slack.

**Definition 1.1 (Uniform palette slack for the induced-C₄-free class).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.Claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.Claim` (`✓ std3`).

*Citation.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

The C₄ branch of Question 1 on page 10 asks for one nonnegative integer c such that every pair of proper colorings from a palette of size k + c is Kempe equivalent on every finite k-colorable graph with no induced C₄ for positive k. A proper coloring can leave labels unused.

**Theorem 1.2 (Three-colorable graphs with separated colorings for arbitrary slack).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

For slack c take m = max(4, c + 3) and k = m − c. Start from the direct product of the complete graphs on m and three vertices. Both coordinates differ on each edge, so each coordinate gives a proper coloring after projection from the prime cyclic cover.

For first-coordinate labels i and j, the corresponding base subgraph is the six-cycle through (i,0), (j,1), (i,2), (j,0), (i,1), and (j,2). The prime cover makes its preimage connected. All colorings reachable from the first-coordinate coloring are global permutations and use all m labels. The second-coordinate coloring uses only three, so these two colorings occupy distinct Kempe classes with palette k + c.

The cover has no ordinary four-cycle. Any induced copy of C₄ would also give an ordinary copy.

**Theorem 1.3 (No uniform palette slack exists for induced-C₄-free graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result` (`✓ std3`). ∎

*Resolves.* `Problems/belavadi-cameron-question-one-induced-c4` (refuted) by `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"belavadi-cameron-question-one-induced-c4","declaration_gid":"D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

For the proposed slack, apply the counterexample, widen the three-color palette to k, and use the two separated colorings to contradict the claimed single class. This answers the C₄ branch.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.Claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.counterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`
- Dependency: [D5/S3/Combinatorics/Graph/Kempe/Swaps](Swaps.md)
- Dependency: [D5/S3/Combinatorics/Graph/Kempe/VoltageCover](VoltageCover.md)
