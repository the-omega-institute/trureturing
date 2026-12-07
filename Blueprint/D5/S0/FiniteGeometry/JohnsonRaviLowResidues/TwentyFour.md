# Johnson–Ravi Problem 7.1 at residue distance twenty-four

## Abstract

Attained ordered triple maxima at residue distance twenty-four modulo 81.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.greatest_ordered_triple_count_twenty_four`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.greatest_ordered_triple_count_twenty_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and min(r,81−r)=24. In the ternary vector space (ℤ/3ℤ)ⁿ, take finite sets A and B of sizes s and t, with 27≤s≤81 and s,t≤3ⁿ. The greatest count of ordered triples (a,b,b′) in A × B × B with a+b=b′ is st−24(s−24).

In dimensions at least four, attainment for s≥28 uses full rank-four cosets and a partial coset of 24 points. The complementary construction handles r=57. For s=27 the count follows from the 27-shift endpoint when n≥4. When n=3, the shift set is the whole space and t=24, so each ordered pair in B contributes exactly once.

For the upper bound, the loss of a shift is t minus the number of points it translates within B. With at most 27 shifts of loss below 24, a 27-shift bound suffices. Otherwise four independent low-loss shifts of minimum total loss determine a rank-four subspace. Rounding B by majority in its cosets splits the low-shift loss over the two signs of the edits. The ordinary and horizontal wrapped cases follow from the fiber charges. In the transverse wrapped case the same minimum basis bounds the horizontal overlaps, and the cross-fiber count and occupancy spread bound the transverse overlaps. The partition inequality then gives the required loss.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses, the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The correction factor is zero at r=24 and 33 at r=57. At either residue the expression is the integer cast of the natural maximum.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.greatest_ordered_triple_count_twenty_four`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition](TwentyFourPartition.md)
