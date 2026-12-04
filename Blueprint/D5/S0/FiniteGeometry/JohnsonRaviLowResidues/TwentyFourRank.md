# Horizontal overlap from a minimum-weight independent family

## Abstract

A weighted rank bound on horizontal overlaps of the two edit signs.

**Theorem 1.1 (The weight of an admissible replacement).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.weight_le_of_notMem_span_omitting`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.weight_le_of_notMem_span_omitting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Replacing one basis member preserves independence when the new vector lies outside the span of the unchanged members. Minimum total weight then forces the replacement to have at least the weight of the omitted member.

**Theorem 1.2 (A joint overlap bound for selected fibers).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.live_horizontal_rank_overlap`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.live_horizontal_rank_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Choose a minimum-total-loss independent family of four shifts from L. Let c be its maximum loss and let P be a lower bound on its total loss. Below a threshold v≤c, the candidates lie in the span of the chosen family members below v. There are at most three such members, and each costs at least c−v+1 from the total deficit 4c−P.

Index the horizontal fibers of the two edit signs together. For a selected subfamily, count the levels of the ambient loss above the modular baseline and the mass of the omitted fibers. The resulting rank deficit reduces the overlap bound on the selected fibers. The squared sizes of the omitted fibers bound their within-fiber pairs.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.live_horizontal_rank_overlap`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank.weight_le_of_notMem_span_omitting`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree](TwentyThree.md)
