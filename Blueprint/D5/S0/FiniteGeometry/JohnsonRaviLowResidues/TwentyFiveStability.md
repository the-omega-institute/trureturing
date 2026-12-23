# Rank-four majority stability under loss at most twenty-four

## Abstract

Every additional low-loss shift preserves the majority rounding.

**Theorem 1.1 (Ambient stability of majority rounding).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability.majority_stable_of_cap24`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability.majority_stable_of_cap24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let B be a finite set in a ternary vector space. If four independent shifts and a further shift a each have loss at most 24, translation by a preserves the majority rounding of B in cosets of the span of the four shifts.

A shift outside the span transports an orbit to the aligned rank-five product. A change in majority status gives mixed sections, and complementation and relabeling orient the three sections while preserving the loss bounds. Simultaneous compression then forces an eighteen-point section with directional losses zero, nine, nine and nine. Its zero-loss direction would produce a six-point downset with loss three in all three remaining directions.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability.majority_stable_of_cap24`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices](TwentyFiveSlices.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition](TwentyFourPartition.md)
