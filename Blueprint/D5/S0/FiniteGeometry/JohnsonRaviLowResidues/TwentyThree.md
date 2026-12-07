# Johnson–Ravi Problem 7.1 at residue distance twenty-three

## Abstract

Attained ordered triple maxima at residue distance twenty-three modulo 81.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.greatest_ordered_triple_count_twenty_three`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.greatest_ordered_triple_count_twenty_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and min(r,81−r)=23. For 27≤s≤81 and s,t≤3^n, the greatest count of ordered triples (a,b,b′) in A × B × B with a+b=b′, |A|=s and |B|=t is st−23(s−23). For s≥28 feasibility implies n≥4. At r=23 the construction uses full rank-four cosets and 23 points in a rank-three slice of a partial coset. At r=58 use the construction for 3^n−t and complement B. For s=27 and n≥4 the 27-shift theorem gives the same endpoint by reduction modulo 27. For n=3 feasibility gives s=27 and t=23, and the whole shift group counts all t² pairs.

Any 27 selected shifts have total loss at least 23(27−23). If at most 27 shifts have loss below 23, extend them to a set of 27 shifts and charge each remaining shift at least 23. Otherwise take a minimum-total-loss independent family of four low shifts and let c be its largest loss. Every low shift outside the span has loss at least c by exchange. Round B to a majority on cosets of that span. The two edit sizes sum to at most 4c≤88, and the per-axis slice estimate bounds the total cap-22 occupancy charges by the same budget. A low shift moving the rounding would force a mixed quotient orbit of charge at least 98. Thus each low shift preserves the rounding and its loss splits over the two edit signs.

The dominant edit size exceeds the other by 23 or 58. In the ordinary case the partition charge restricts the smaller edit size, and the two overlap bounds give loss at least 23(l−23) on the l low shifts. Equality forces the smaller sign to be empty. In the wrapped case, if all low shifts lie in the span, the omitted-overlap bound gives a surplus of at least six. An outside low shift is impossible at c≤21 by the three largest occupancy bound. At c=22 it forces an empty smaller sign and overlap at most min(36l+442,58²) on the dominant sign of size 58. The affine bound for l≤81 and the all-pairs bound for l≥82 give overlap at most 35l+523. The wrapped loss is therefore at least 23(l−23)+6. At equality with at least 28 low shifts, the rounding has exactly 23 removals at r=23 or 23 additions at r=58. All differences of two edits lie among the low shifts, and each selected shift outside that set has loss exactly 23.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The correction factor is zero at r=23 and 35 at r=58. In both cases the expression equals the integer cast of the natural maximum. The result includes the published 81-point slice with 28≤s≤81 and s<3^(n−1).

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.greatest_ordered_triple_count_twenty_three`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped](TwentyThreeWrapped.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo](TwentyToTwentyTwo.md)
