# Executable interior support in the ladder

## Abstract

A Boolean test and an executable finite family recover literal support at interior maximum labels in columns i with 3 ≤ i and i + 1 < n.

**Definition 1.1 (Earlier labels).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierLabels`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The physical labels are ordered by column, with the false rail first in each column.

**Definition 1.2 (Earlier survivors).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierSurvivors`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierSurvivors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Remove the given deletion set from the earlier labels to obtain the candidates for a separate fifth deletion.

**Definition 1.3 (Start and candidate test).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportTest`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportTest` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Accept if the survivor graph has at least two column starts. With exactly one start, accept when the distinguished deletion loses its incoming boundary and the earlier-candidate filter is nonempty. The test uses the circular or Möbius rail matching at the corresponding seam.

**Definition 1.4 (Boolean classifier).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Require exactly four distinct vertices, all earlier than the distinguished vertex, before applying the start and candidate test.

**Theorem 1.5 (Exact classification).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool_eq_true_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool_eq_true_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either seam, take a distinguished vertex in column i with 3 ≤ i and i + 1 < n, where n is the ladder width. These bounds supply the width premise 3 ≤ n. The classifier accepts a finite set exactly when it belongs to the literal supported family. Every four-set of earlier labels leaves the distinguished vertex and its full successor column intact. The preceding i columns supply at least 2i earlier vertices, so deleting four leaves at least 2i − 4 ≥ 2 earlier survivors. The interior support criterion reduces the two disconnection tests to column starts and boundary loss, and the local candidate criterion turns the witness condition into nonemptiness of the filter.

**Definition 1.6 (Executable family).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Enumerate the four-element subsets of the earlier labels and retain those that pass the start and candidate test.

**Theorem 1.7 (Equality with the literal family).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same bounds and for either seam, the executable and literal families are equal as finite sets of vertex sets. Membership in the enumeration supplies the cardinality and label checks of the classifier, so its exact classification gives both inclusions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierLabels`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.earlierSurvivors`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.executableSupportedFourSets_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportTest`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool_eq_true_iff`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates](EarlierCandidates.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling](FiveDeletionSupportedShelling.md)
