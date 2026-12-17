# Five-cut shellability of Chandrakar’s labelled hexagonal grids

## Abstract

Shellability of the five-cut complexes of Chandrakar's labelled hexagonal grids.

**Theorem 1.1 (Question 5.1 at k = 5 for every m,n ≥ 1).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five` (`✓ std3`). ∎

*Resolves.* `Problems/chandrakar-2025-question-5-1-k5` (proved) by `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chandrakar-2025-question-5-1-k5","declaration_gid":"D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

For all positive integers m,n, the five-cut complex of `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hex` is shellable under the paper's void convention. Its facets are complements of the disconnected induced five-sets.

The edge ranges bound the degree by three and exclude a rectangle across the two halves of the labels. Every edge crosses these halves, so each closed walk has even length. This excludes a five-cycle and gives the remaining hypothesis of `D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.hasCutShelling_five_of_maxDegree_le_three`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.hasCutShelling_five_of_maxDegree_le_three`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex](ChandrakarHex.md)
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling](FiveCutShelling.md)
