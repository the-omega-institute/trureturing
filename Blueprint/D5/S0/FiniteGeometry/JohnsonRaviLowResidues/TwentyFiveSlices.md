# Coupled slice losses and the six-point obstruction

## Abstract

Transverse overlap constrains all three columns of an axial slicing.

**Theorem 1.1 (The range of the section sizes).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.sectionRange_le_transverseLoss`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.sectionRange_le_transverseLoss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For three finite sections the largest size minus the smallest size is a lower bound for their cyclic transverse loss.

**Theorem 1.2 (The sum of the ranges across three columns).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.column_ranges_le_transverseLoss`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.column_ranges_le_transverseLoss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Slice all three sections along the same horizontal axis. In each of the three columns, subtract the smallest section size from the largest. The sum of those three differences is at most the transverse loss.

**Theorem 1.3 (The remaining aligned loss pattern).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.compressed_only_pattern_of_product`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.compressed_only_pattern_of_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

An aligned set in a rank-four ternary grid times ℤ/3ℤ has section sizes (81 − m, u, v) with m ≤ 40 and u ≤ v ≤ 40. If all four horizontal coordinate losses and the transverse unit loss are at most 24, some common compression sequence preserves the sizes and yields coordinate downsets. It forces sizes (42, 18, 18), total losses (39, 27, 27), and directional triples consisting of (21, 0, 0) and three copies of (6, 9, 9).

**Theorem 1.4 (The six-point obstruction).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.exceptional_downsets_impossible`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.exceptional_downsets_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

An eighteen-point coordinate downset cannot have losses zero, nine, nine and nine along its four axes. The zero-loss axis has three identical six-point slices. A slice would have loss three in all three remaining directions. Its ordered sizes along one axis must be (0, 3, 3) or (1, 1, 4). In the first case the other losses are even. In the second the slices of sizes one, one and four contribute exactly two, two and four to the remaining loss, which would have to be six.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.column_ranges_le_transverseLoss`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.compressed_only_pattern_of_product`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.exceptional_downsets_impossible`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.sectionRange_le_transverseLoss`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression](TwentyFiveCompression.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveMixedCertificate](TwentyFiveMixedCertificate.md)
