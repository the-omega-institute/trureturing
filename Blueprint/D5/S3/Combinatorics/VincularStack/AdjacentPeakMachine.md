# Sortable Inputs of the Adjacent Peak Stack

## Abstract

The adjacent peak stack gives a pattern-avoidance characterization of its sortable inputs.

**Theorem 1.1 (The sortable inputs).**

Lean statement: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, Giulio Cerbai, Carine Khalil, Vincent Vajnovszki (2020). *Catalan and Schröder permutations sortable by two restricted stacks*. DOI: [10.1016/j.ipl.2021.106138](https://doi.org/10.1016/j.ipl.2021.106138). URL: <https://arxiv.org/abs/2004.01812v2>.

*Commentary.*

For each word with distinct natural-number entries, the stack output avoids 231 if and only if the input avoids 1324 and 2314. The two push guards agree whenever the incoming value is absent from the tail below the top of the stack. During a run on distinct entries, the unread input and the stack stay disjoint, which gives this hypothesis at every push. At each new left-to-right minimum the classical stack emits the entries above the previous minimum. Each resulting block must avoid 213, and their output concatenation must decrease. Baril and coauthors give the classical avoidance characterization in Section 3. The transfer to the adjacent rule is derived here.

**Theorem 1.2 (Pattern containment in a subword).**

Lean statement: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, Giulio Cerbai, Carine Khalil, Vincent Vajnovszki (2020). *Catalan and Schröder permutations sortable by two restricted stacks*. DOI: [10.1016/j.ipl.2021.106138](https://doi.org/10.1016/j.ipl.2021.106138). URL: <https://arxiv.org/abs/2004.01812v2>.

*Commentary.*

On any list, a four-entry subword satisfying a less than b, c less than b, and b less than d keeps those inequalities in the whole list. Under distinctness the two possible orders of a and c give classical 1324 and 2314.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono`
- Truth anchor: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid`
- Dependency: [D5/S3/Combinatorics/Permutation/ClassicalPattern213](../Permutation/ClassicalPattern213.md)
