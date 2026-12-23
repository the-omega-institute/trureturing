# Occupancy charges and wrapped overlap bounds

## Abstract

Fiber loss charges and a finite inequality for wrapped occupancies.

**Theorem 1.1 (Fiber charges for both edit signs).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For an independent family of four shifts whose losses are at most c, the sum of the cap-dependent occupancy charges over the two signs of the majority edits is at most the total loss of the four shifts. Caps at most 14 use the row at 14, caps from 15 through 23 use their checked three-slice bounds, and caps at least 24 give zero charges.

**Theorem 1.2 (Classification of the wrapped occupancy lists).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For caps from 14 through 23, a pair is in the finite list of wrapped cases exactly when both lists are nonincreasing with entries from 1 through 40, the first mass is 57 plus the second, the joint charge is at most four times the cap, and the two largest-minus-third-largest spreads sum to at most 23. For each spread, a missing first or third occupancy is read as zero.

The bounded partition generator takes the part cost as a parameter. Each step chooses a positive head within the occupancy cap, uses it as the cap for the tail, and deducts its mass and charge. The outer enumeration sets the two masses and the joint charge budget and filters by the spread bound.

**Theorem 1.3 (The wrapped partition inequality).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a wrapped pair of lists and admissible numbers of horizontal and transverse shifts, take the horizontal cap plus the smaller of k times the transverse per-shift cap and the cross-fiber pair cap. Also cap the sum by the total number of pairs. The result is at most (M−24)(h+k)+576, where M is the combined occupancy and h and k are the shift counts. The finite check uses the shared affine breakpoint bound with offset 576.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.cap_edit_budget`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrappedCases_complete`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition.wrapped_partition_implication24`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank](TwentyFourRank.md)
