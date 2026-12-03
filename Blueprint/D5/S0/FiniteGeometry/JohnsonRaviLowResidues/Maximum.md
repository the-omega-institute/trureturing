# Johnson–Ravi Problem 7.1 at ten residues modulo 81

## Abstract

The ordered triple maximum for 28 through 81 shifts at residue distance two through six.

**Theorem 1.1 (The attained maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Write r=t mod 81 and q=min(r,81−r). For 28≤s≤81, s<3^(n−1), 0<t<3^n, and 2≤q≤6, the greatest count is st−q(s−q). The count uses ordered triples (a,b,b′) in A × B × B with a+b=b′ and cardinalities s and t. Fill whole rank-four cosets and put q points in a rank-three subspace of one additional fiber. The chosen shifts contain that subspace, so all q² ordered pairs in the partial fiber contribute. At residues 81−q, take the complement, which preserves directional losses. For the upper bound, if at most 27 shifts have loss below q, extend them to a set of 27 shifts and apply the 27-shift bound. Every remaining shift costs at least q. For q≤5, the 27-shift bound excludes more than 27 low-loss shifts. If q=6 and more than 27 selected shifts have loss below six, choose four linearly independent shifts from among them. Their total basis loss is at most 20, so majority rounding in their rank-four span makes six one-sided edits. The surviving low-loss shifts stabilize the rounded set, and the ordered pairs of edited points bound the total saving by 36.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Since 3³=27<s≤81=3⁴, the least power of three at least s is h=81. With N=3^n, the bound s<N/3 implies s<3^(n−1). The Euclidean remainder r satisfies 0<r<81 because q is at least two. For r=q the correction max(0,r−27,2r−81) vanishes. For r=81−q it equals 81−2q. In both cases the signed expression s(t−r)+r²−(81−s)max(0,r−27,2r−81) equals the cast of the attained natural-number maximum.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers](../JohnsonRaviTransverseCubeFibers.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy](../JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds](../JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.md)
