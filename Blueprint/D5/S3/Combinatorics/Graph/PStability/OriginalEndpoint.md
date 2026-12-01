# The arbitrary-family clause of Conjecture 6.1

## Abstract

Every proposed polynomial has infinitely many graphic exceptions in some P-stable family.

The carrier is the set of nonincreasing finite natural degree vectors with even sum. The downward ratio is Equation (1) of Erdős, Miklós and Soukup (arXiv:2405.12013v2). Relabeling a padded half-graph to sorted labels puts the exact upward identity and the finite Appendix bounds on the same sequence.

**Definition 1.1 (Transport of realization fibers).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.realizationRelabel`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.realizationRelabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A bijection of vertex labels sends each realization to a graph with the relabeled natural degree vector.

**Definition 1.2 (Transport of signed perturbations).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.perturbedRelabel`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.perturbedRelabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The same bijection transports the distinct labels witnessing the two signed changes and preserves the entire perturbed fiber.

**Definition 1.3 (The two-coordinate decrease).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.decrease`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.decrease` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract one at each of two chosen coordinates in the integer degree vector.

**Definition 1.4 (The downward ratio in Equation (1)).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paperDown`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paperDown` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the realization counts of the decreased vectors over increasing index pairs and divide by the base count.

**Theorem 1.5 (Agreement with Equation (1)).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.downRatio_eq_paperDown`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.downRatio_eq_paperDown` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Increasing index pairs represent unordered distinct pairs on the sorted labels. The downward fibers have the same counts in both expressions.

**Definition 1.6 (Sorted even-sum vectors).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.DegreeSequence`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.DegreeSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier records a length and a nonincreasing natural vector whose sum is even.

**Definition 1.7 (Sequence length).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.length`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.length` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the length from the carrier.

**Definition 1.8 (The degree vector).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.degrees`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.degrees` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the natural degree at each finite index.

**Definition 1.9 (Graphic sequences).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.IsGraphic`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.IsGraphic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Require a simple graph with the specified labeled degrees.

**Definition 1.10 (The graphic subtype).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.GraphicSequence`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.GraphicSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep precisely the sequences with an inhabited realization fiber.

**Definition 1.11 (Length on the graphic subtype).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicLength`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the length of the underlying sequence.

**Definition 1.12 (Upward ratio on graphic sequences).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicUp`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicUp` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the upward ratio on the underlying degree vector.

**Definition 1.13 (Downward ratio on graphic sequences).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicDown`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicDown` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the downward ratio on the underlying degree vector.

**Definition 1.14 (Mixed ratio on graphic sequences).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicMixed`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicMixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the mixed ratio on the underlying degree vector.

**Definition 1.15 (Paper ratio on the full carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.partialRatio`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.partialRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use Equation (1) on the underlying degree vector.

**Theorem 1.16 (Degree bound for graphic sequences).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_degree_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_degree_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex in a graph realizing the sequence has degree strictly less than the length.

**Theorem 1.17 (Positive denominator).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_denominator_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_denominator_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Graphicness supplies a member of the finite realization fiber.

**Definition 1.18 (Sorting by relabeling).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose an equivalence from the finite index type that orders the given degrees.

**Theorem 1.19 (Nonincreasing degrees after sorting).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels_antitone`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chosen equivalence lists the degrees in descending order.

**Definition 1.20 (A sorted graphic sequence from a labeled graph fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.toGraphicSequence`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.toGraphicSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sort the degrees, transport a realization to the new labels, and use the degree-sum identity for parity.

**Definition 1.21 (Sorted padded half-graph sequence).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paddedSequence`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paddedSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the prescribed number of new universal labels and sort the resulting degree vector.

**Definition 1.22 (Realization of the padding hypotheses).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.halfGraphPadding`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.halfGraphPadding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sorted padded half-graphs have the required length, upward identity, exponential source bound and normalized Appendix comparisons.

**Definition 1.23 (P-stability on the paper carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperPStable`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperPStable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One polynomial bounds Equation (1) for every graphic member of the family. The family may also contain nongraphic members.

**Definition 1.24 (The unrestricted conjectured polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperUniversalBound`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperUniversalBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One polynomial is required to have a finite set of graphic violations in each P-stable family.

**Theorem 1.25 (A graphic P-stable family for each degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_family_above_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_family_above_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every member is graphic and the lengths are unbounded. Every polynomial of degree at most the specified bound is exceeded by every sufficiently long member of that family.

**Theorem 1.26 (Infinitely many graphic violations).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_infinitely_many_violations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_infinitely_many_violations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a given polynomial, select the family for its degree. A finite violating set would have bounded lengths, contradicting eventual violation at unbounded lengths.

**Theorem 1.27 (Refutation of the arbitrary-family clause).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_no_universal_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_no_universal_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proposed universal polynomial fails on infinitely many graphic sequences in the family chosen for its degree. The separate simple-region clause remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.DegreeSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.GraphicSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.IsGraphic`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperPStable`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.PaperUniversalBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.decrease`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.degrees`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.downRatio_eq_paperDown`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicDown`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicMixed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphicUp`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_degree_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.graphic_denominator_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.halfGraphPadding`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.length`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paddedSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paperDown`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_family_above_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_infinitely_many_violations`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.paper_no_universal_polynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.partialRatio`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.perturbedRelabel`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.realizationRelabel`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.sortedLabels_antitone`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint.toGraphicSequence`
- Dependency: [D5/S3/Combinatorics/Graph/PStability/Appendix](Appendix.md)
- Dependency: [D5/S3/Combinatorics/Graph/PStability/HalfGraph](HalfGraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/PStability/Join](Join.md)
- Dependency: [D5/S3/Combinatorics/Graph/PStability/PaddingScale](PaddingScale.md)
