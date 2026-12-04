# Mixed-section check for occupancy (42, 19, 20)

## Abstract

Masked replay of the distance-26 mixed-section check for occupancy (42, 19, 20) at index 39.

**Theorem 1.1 (The occupancy passes the mixed-section check).**

$$\operatorname{checkSize}((42, 19, 20)) = \operatorname{true}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine19And20.checked_39_19_20` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The kernel checks the stored requirements and eligible direction lists, the coverage of the direction and pair-sum masks, and the minority profiles tested with those masks.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine19And20.checked_39_19_20`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtFortyReplay](TwentySixMixedAtFortyReplay.md)
