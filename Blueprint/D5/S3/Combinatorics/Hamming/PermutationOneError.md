# One-Error Reports of Permutations

## Abstract

The minimum number of distinct radius-one reports of a finite permutation family equals its size minus a maximum matching in the distance-two graph. It also equals that graph's independence number.

**Definition 1.1 (Distance-two graph).**

Lean statement: `D5/S3/Combinatorics/Hamming/PermutationOneError.distanceTwo`

*Formalization.* `D5/S3/Combinatorics/Hamming/PermutationOneError.distanceTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertices are the permutations in the finite family. Two permutations are adjacent when they differ at exactly two positions.

**Definition 1.2 (Admissible reports).**

Lean statement: `D5/S3/Combinatorics/Hamming/PermutationOneError.IsReport`

*Formalization.* `D5/S3/Combinatorics/Hamming/PermutationOneError.IsReport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose one function on the carrier for each permutation. This function may disagree with its permutation at at most one position.

**Theorem 1.3 (Exact minimum and its matching certificate).**

Lean statement: `D5/S3/Combinatorics/Hamming/PermutationOneError.sharp_report_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/PermutationOneError.sharp_report_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two distinct permutations can share a report exactly when they are adjacent. The triangle inequality and the two-position minimum for distinct permutations give necessity. Changing one of the two disagreements gives a common report. Since such permutations differ by a transposition, the graph has a bipartition by sign.

A maximum Hall deficiency gives an independent set and a matching whose sizes sum to at least the family size. Independent sets require distinct reports. Each matched edge can share one report, with every unmatched permutation reporting itself. These lower and upper counts meet, so the matching, the independent set and the report family all attain the respective optima.

An independent set here is a subfamily whose distinct permutations differ in at least three positions. The result includes an empty family and an empty carrier.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/PermutationOneError.IsReport`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PermutationOneError.distanceTwo`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PermutationOneError.sharp_report_count`
