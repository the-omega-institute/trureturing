# Belavadi–Cameron Question 1 for induced-C₄-free graphs

## Abstract

Belavadi and Cameron's C4-free branch has three-colorable counterexamples for every palette slack at k = 3.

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

*Acknowledgement.* Lucas De Meyer, Clément Legrand-Duchesne, Jared León, Tim Planken and Youri Tamitegama (2025). *A Recolouring Version of a Conjecture of Reed*. DOI: [10.48550/arXiv.2502.10147](https://doi.org/10.48550/arXiv.2502.10147). URL: <https://arxiv.org/abs/2502.10147v1>.

*Commentary.*

Fix k = 3 and take m = 3 + c. De Meyer, Legrand-Duchesne, León, Planken and Tamitegama use the tensor product K₃ × Kₘ and its two coordinate colorings in the proof of Theorem 4(ii), §3.3 of arXiv:2502.10147v1. Their frozen-coloring criterion in §1.1 (also used in §2, Lemma 2.1) preserves the color partition under Kempe changes. Belavadi and Cameron's Lemma 1 gives the partition obstruction and their Lemma 3 and Corollary 1 already settle zero slack for induced-C₄-free graphs. The present construction uses the product with the coordinates transposed and pulls its two proper colorings back along a prime cyclic cover.

For first-coordinate labels i and j, the corresponding base subgraph is the six-cycle through (i,0), (j,1), (i,2), (j,0), (i,1), and (j,2). The constructed cover makes its preimage connected. All colorings reachable from the first-coordinate coloring are global permutations of it. The vertices ((0,0),0) and ((0,1),0) share the first-coordinate color and have distinct second-coordinate colors even after embedding them in the larger palette. Hence the two colorings have different partitions and are Kempe inequivalent for every m ≥ 3.

For m ≥ 4 the base product contains an induced C₄ (two distinct rows and two disjoint pairs of columns). The prime cyclic lift supplies the four-cycle exclusion while preserving the frozen partition. Any induced copy of C₄ would also give an ordinary copy. Literature priority beyond the cited construction and scoped search is unverified.

**Theorem 1.3 (No uniform palette slack exists for induced-C₄-free graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result` (`✓ std3`). ∎

*Resolves.* `Problems/belavadi-cameron-question-one-induced-c4` (refuted) by `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"belavadi-cameron-question-one-induced-c4","declaration_gid":"D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Acknowledgement.* Lucas De Meyer, Clément Legrand-Duchesne, Jared León, Tim Planken and Youri Tamitegama (2025). *A Recolouring Version of a Conjecture of Reed*. DOI: [10.48550/arXiv.2502.10147](https://doi.org/10.48550/arXiv.2502.10147). URL: <https://arxiv.org/abs/2502.10147v1>.

*Commentary.*

For the proposed slack, apply the counterexample with k = 3 and use the two separated colorings with palette 3 + c to contradict the claimed single class. This answers the C₄ branch.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.Claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.counterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.result`
- Dependency: [D5/S3/Combinatorics/Graph/Kempe/Swaps](Swaps.md)
- Dependency: [D5/S3/Combinatorics/Graph/Kempe/VoltageCover](VoltageCover.md)
