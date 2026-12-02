# The transverse occupancy bound for seventeen shifts

## Abstract

A joint bound on horizontal deficit and transverse spread for seventeen shifts.

**Theorem 1.1 (A strict deficit forces an exceptional fiber).**

$$s \in \{7,9,11,13,15\} \land R = r \land H \leq h \land G \leq f \land (s = 9 \implies \operatorname{d}\left(r\right) \leq 6) \land q \leq \operatorname{min}\left(\operatorname{d}\left(r\right), 9\right) - 2 \land h \leq (s - 1)q \land f \leq q \land h + (17 - s)q < \operatorname{Deficit}\left(r\right) \implies s = 7 \land \operatorname{d}\left(r\right) = 6 \land q = 4 \land h = 24 \land G = 3 \land \exists i \in I, \operatorname{Exceptional}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate.strict_deficit_forces_exceptional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each fiber has three parallel cubes with occupancies between zero and twenty-seven. Its residue is their sum modulo twenty-seven. Its spread is the maximum occupancy minus the minimum occupancy. Its horizontal bound is the sum of the three cube deficit bounds for the chosen horizontal shift count. The finite index set I may lie in any type. The three occupancy functions are a, b and c. Write R for the sum of the fiber residues, H for the sum of their horizontal bounds and G for the sum of their spreads. Write h for the total horizontal deficit and f for the spread budget. Write d for cyclic distance and Deficit for the seventeen-shift target deficit, 17 times the residue representative plus ten times its omitted-shift bound minus its square. Subtraction of natural numbers truncates at zero. Exceptional means that the occupancies form one of the two multisets specified below.

For each horizontal count, a table gives a lower potential by residue and exact spread up to seven. The local inequalities compare the table with each occupancy triple. The composition inequalities compare an entry at the sum of two residues and spreads with the sum of their entries. Induction on the finite family then bounds its total horizontal deficit from below by the potential at its total residue and spread.

Apply both budgets and the strict upper threshold to the table entries for both signs of each residue. Only horizontal count seven, cyclic distance six and transverse budget four survive. For the two residues at distance six, the ordinary seven-shift table has potential at most twenty-four among spreads zero through four only at spread three, where it equals twenty-four. The horizontal cap then gives h = 24, and the total spread is G = 3. A second seven-shift table applies when both occupancy multisets {0,3,3} and {24,24,27} are absent. At distance six and spread at most four it gives a horizontal deficit greater than twenty-four. That exceeds the horizontal budget, so some fiber must have one of the two exceptional multisets.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate.strict_deficit_forces_exceptional`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum](JohnsonRaviFifteenShiftMaximum.md)
