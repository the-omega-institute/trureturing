# Incidence of Four Minimal Threshold Sets

## Abstract

Classify four minimal weighted threshold rows on at most four mixed patterns.

**Theorem 1.1 (Five shapes and their possible repeated columns).**

$$\begin{aligned}\operatorname{MinimalThresholdCover}\left(w, q, M\right) \land \operatorname{Card}\left(M\right)=4 \land b\le4 \Rightarrow\\b=4 \land \operatorname{AllNegative}\left(w\right)<q \land \operatorname{FiveShapes}\left(M\right)\\\land \operatorname{PositiveMultiplicities}\left(M\right) \land \operatorname{ComparableRepeats}\left(M\right) \land \operatorname{SingletonCenters}\left(M\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourPatternIncidence.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let w be integer weights on a finite set of axes and q the signed-score threshold. The four members of M are inclusion-minimal feasible positive sets and every feasible positive set contains a member. Suppose there are at most four mixed membership patterns, counted by b.

There are exactly four mixed patterns and the all-negative sign vector is infeasible. In some numbering of the four patterns, the induced rows are the singletons, the complements of singletons, a singleton opposite a triangle, a star opposite a triple, or a triangle with a pendant edge. In every numbering each occupied group has positive multiplicity. Two repeated columns are comparable by inclusion of their positive rows. The singleton opposite a triangle and the center of the star each have multiplicity one when the shape is expressed in its respective numbering.

The threshold test for a coalition gives twice its weight minus the total weight at least q. Equivalently the coalition weight is at least the ceiling of half the sum of q and the total weight. The mixed rows retain inclusion. The Sperner bound forces four groups and the antichain classification leaves six shapes. A singleton or triple forces the other rows to have equal sizes. For four pairs, the two missing edges either meet or are disjoint. Opposite cycle edges and the two diagonals have equal combined weight, ruling out the cycle. An exchange of axes between incomparable repeated patterns forces opposite strict inequalities on the two weights. A partial substitution in the two center cases also forces opposite strict inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourPatternIncidence.classification`
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill](OddClassBoundaryFill.md)
