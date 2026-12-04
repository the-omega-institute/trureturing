# Ordinary and horizontal wrapped edits

## Abstract

Ordinary and horizontal wrapped edits.

**Theorem 1.1 (Edits with size difference 26).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.ordinary26_loss`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.ordinary26_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Assume the cap-25 charge bound and an 81-point subspace over which each fiber of the larger edit has at most 40 points. A pair of edits of total size at most 100 and size difference 26 contributes total loss at least 26(|L| − 26) when |L| is at least 28 and every shift in L has loss at most 25 on the smaller edit. The size bounds give at most 37 points in the smaller edit, so each of its fibers also has at most 37 points. The subspace cardinality forces the ambient dimension to be at least four.

**Theorem 1.2 (A horizontal loss estimate for the larger wrapped edit).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.wrapped26_horizontal_loss`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.wrapped26_horizontal_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For at least 28 shifts in an 81-point subspace, the larger edit alone contributes at least 26(|L| − 26) + 12 if its size lies between 55 and 77 and each subspace fiber has at most 40 points. Each fiber of size z contributes min(z, 27) to the clipped mass. The inequality 27z ≤ 40 min(z, 27) bounds the total clipped mass below by the ceiling of 27 times the edit size divided by 40.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.ordinary26_loss`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.wrapped26_horizontal_loss`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixEditProfile](TwentySixEditProfile.md)
