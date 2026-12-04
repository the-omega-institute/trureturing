# Wrapped edit occupancies

## Abstract

Transverse shifts and wrapped edit occupancies at residue distance twenty-three.

**Theorem 1.1 (Excluding a transverse shift at budget 84).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.cap21_wrapped_no_transverse`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.cap21_wrapped_no_transverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The dominant and smaller edits X and Y have sizes differing by 58. Each quotient fiber of either sign has size at most 40, and the two capped-profile charges sum to at most 84. A shift of X with loss at most 22 must belong to H. Each capped-profile charge covers the fiber occupancy, so the edit sizes sum to at most 84. An outside shift would force the largest occupancy and two distinct orbit neighbors within 22 of it. Counting the three largest occupancies and the remaining mass then forces charge at least 85.

**Theorem 1.2 (An overlap bound in the cap-22 case).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.wrapped_transverse_of_live_rounding`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.wrapped_transverse_of_live_rounding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let H be the span of four independent shifts in L. A distinguished basis shift has loss 22 on B, and every outside shift in L has loss at least that much. The rounding B₀ is stable under L, and X and Y are the two ordered edit signs with |X|=58+|Y|. Assume a shift in L outside H with loss at most 22, fiber sizes at most 40 for both signs, and total cap-22 charge at most 88. Then Y is empty and the overlap of L with X is at most min(36|L|+442,58²).

The outside shift forces a largest fiber and its two orbit neighbors within a spread of 22. The charge bound forces zero smaller-sign mass and at most one point beyond the three largest fibers. For shifts in H, the distinguished loss splits over the fibers. If a nonzero ternary shift preserves every point's membership in a fiber, periodicity forces its size to be divisible by three. The marked-loss estimate bounds the horizontal overlap, and each outside shift loses at least 22 points of X once Y is empty. Since X then has size 58 and each ordered pair determines its shift, the all-pairs bound is 58².

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.cap21_wrapped_no_transverse`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped.wrapped_transverse_of_live_rounding`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile](CappedFiberProfile.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/EighteenNineteen](EighteenNineteen.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry](../JohnsonRaviTwentyOneLocalGeometry.md)
