# Occupancy charges and wrapped overlap bounds

## Abstract

Fiber loss charges and a finite inequality for wrapped occupancies.

**Theorem 1.1 (Fiber charges for both edit signs).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a rank-four basis whose shifts have loss at most c, where 14≤c≤23, the sum of the cap-dependent occupancy charges over the two signs of the majority edits is at most the total loss of the four shifts. Each charge comes from the corresponding three-slice bounds.

**Theorem 1.2 (Completeness of the wrapped occupancy lists).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The finite list of wrapped cases contains each pair of positive, nonincreasing occupancy lists that satisfies the cardinality, cap-cost and spread constraints in the theorem.

**Theorem 1.3 (The wrapped partition inequality).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a wrapped pair of lists and admissible numbers of horizontal and transverse shifts, take the horizontal cap plus the smaller of the transverse per-shift bound and the cross-fiber pair bound. Also cap the sum by the total number of pairs. The result is at most (M−24)(h+k)+576, where M is the combined occupancy and h and k are the shift counts. The finite check uses the breakpoints of the transverse bound.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank](TwentyFourRank.md)
