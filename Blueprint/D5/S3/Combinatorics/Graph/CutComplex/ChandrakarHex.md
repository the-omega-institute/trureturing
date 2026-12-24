# Four-cut shellability of Chandrakar’s labelled hexagonal grids

## Abstract

Shellability of the four-cut complexes of Chandrakar's labelled hexagonal grids.

**Definition 1.1 (One-based vertex labels).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.Vertex` (`✓ std3`).

*Citation.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

For m,n ≥ 1 there are 2m + 2n + 2mn vertices. The paper labels them from 1 through 2m + 2n + 2mn. The Lean vertex type uses Fin of that size and the label of v is v.val + 1.

**Definition 1.2 (The four undirected edge families of Definition 2.1).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hex`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hex` (`✓ std3`).

*Citation.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

Write q = n + mn and h = m + q. All intervals below include both endpoints. In each family i is the smaller label.

E₁ contains {i, i + h} for i ∈ [1,m] ∪ [q + 1,h].

E₂ contains {i, i + q} for i ∈ [m + 1,h].

E₃ contains {i, i + h + 1} for i ∈ [1,h − 1].

E₄ contains {i, i + h + 2} for t(m + 1) ≤ i ≤ t(m + 1) + m − 1 and 1 ≤ t ≤ n − 1. This family is empty when n = 1.

Adjacency accepts each edge in either direction and is decidable.

**Theorem 1.3 (Question 5.1 at k = 4 for every m,n ≥ 1).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four` (`✓ std3`). ∎

*Resolves.* `Problems/chandrakar-2025-question-5-1-k4` (proved) by `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chandrakar-2025-question-5-1-k4","declaration_gid":"D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

For every pair of positive integers m,n, the four-cut complex of the paper-labelled H₁×ₘ×ₙ is shellable. Its facets are the complements of disconnected induced four-sets, with the void convention of `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.HasCutShelling`.

The edge ranges bound each degree by three. All edges run between the two halves of the labels, and the ranges exclude a rectangle of four edges between two labels in each half. These facts give both hypotheses of `D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.hasCutShelling_four_of_maxDegree_le_three`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.HasCutShelling`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.hasCutShelling_four_of_maxDegree_le_three`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling](FourCutShelling.md)
