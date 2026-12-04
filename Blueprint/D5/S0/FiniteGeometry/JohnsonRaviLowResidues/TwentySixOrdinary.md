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

For at least 28 shifts in an 81-point subspace, the larger edit alone contributes at least 68 + 42(|L| − 28) if its size lies between 55 and 80 and each subspace fiber has at most 40 points. Let m be the sum of min(z, 27) over fiber sizes z and let k count the fibers of size greater than 27. The cap gives |X| ≤ m + 13k and 27k ≤ m, which force m ≥ 42 when |X| ≥ 55. The deficit at every size from 55 through 80 is at least 26, so the horizontal deficit estimate gives 26 + 42(|L| − 27) = 68 + 42(|L| − 28). In particular this implies the required loss 26(|L| − 26) on the wrapped branch.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.ordinary26_loss`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary.wrapped26_horizontal_loss`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixEditProfile](TwentySixEditProfile.md)
