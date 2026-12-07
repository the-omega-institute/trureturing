# Horizontal and transverse bounds for eighteen shifts

## Abstract

Horizontal and transverse bounds for eighteen shifts

**Theorem 1.1 (The joint deficit and spread bound).**

$$s \in \{7,9,11,13,15,17\} \land R = r \land H \leq h \land G \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{d}\left(r\right), 9\right) \land h \leq (s - 1)q \land h + (18 - s)q < \operatorname{Deficit18}\left(r\right) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate.strict_deficit_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a finite set of indices, and let a, b and c be occupancy functions with values in Fin 28. Write R for the sum of their triple residues in Z/27Z, H for the sum of the refined horizontal bounds at prefix size s and cap q, and G for the sum of the spreads. Let h be a natural horizontal budget, r a residue, and d its cyclic distance from zero. Deficit18 is eighteen times the residue representative plus nine times the omitted-shift minimum, minus the square of the representative. All natural subtractions truncate at zero.

The occupancies of the three cube slices in each fiber lie between zero and twenty-seven. Their sum modulo twenty-seven supplies a residue, and their maximum minus their minimum supplies a spread. The local horizontal bound includes two additional units in the exceptional occupancy cases at the stated caps. Eight tables cover the six prefix sizes and the three cap ranges for seven shifts. Local inequalities give a potential by occupancy, residue and spread. The composition inequalities and induction bound the potential for a whole finite family of fibers. The terminal inequalities combine the two budgets to exclude any strict deficit below the eighteen-shift threshold.

**Theorem 1.2 (The strengthened nine-shift cube profile).**

$$\operatorname{card}\left(A\right) = 9 \land 0 \in A \land \operatorname{NegationClosed}\left(A\right) \land \operatorname{SpansCube}\left(A\right) \implies \operatorname{CountTriples}\left(A, C\right) + \operatorname{StrongNine}\left(\operatorname{card}\left(C\right)\right) \leq 9\operatorname{card}\left(C\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate.nine_cube_strong_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A and C are finite sets in the ternary cube. The hypotheses say that A has nine elements, contains zero, is closed under negation, and spans the cube over the ternary field. StrongNine denotes the checked occupancy row, and CountTriples counts the ordered triples with shift in A and both points in C.

A symmetric spanning set of nine cube shifts consists of zero and four opposite pairs. If one triple of directions is dependent, normalize the three coplanar directions and split the cube into three planes. The seven plane shifts use the omitted-shift estimate, and the other pair contributes at least twice the spread to the deficit. If all four triples are independent, their bounds sum to three times the total directional deficit with the opposite pairs counted. The rounded average and the earlier nine-shift bound give the stated occupancy row.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate.nine_cube_strong_upper`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate.strict_deficit_impossible`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate](JohnsonRaviSeventeenCertificate.md)
