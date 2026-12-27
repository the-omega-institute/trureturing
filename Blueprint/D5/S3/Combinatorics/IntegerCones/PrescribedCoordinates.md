# Solutions with a prescribed first coordinate and excess

## Abstract

Exact conditions for each negative value of a coordinate among the integer solutions of seven linear inequalities with two prescribed numbers.

For an integer vector v = (a, b, c, d, e) let ex(v) = 3(b + c) + 4d + 5e be its excess. adm(v) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative. sol(v, m, x) says that adm(v) holds, the first coordinate of v is m and ex(v) = x.

The functions a, b, c and d give the first four coordinates of a vector, and neg(v) says that some coordinate of v is negative. All numbers are integers. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Negative second or third coordinates).**

$${(\forall m, p, x, 1 \le p \Rightarrow \left(\left({(\exists v, \operatorname{sol}\left(v, m, x\right) \land \operatorname{b}\left(v\right) = -p)} \Leftrightarrow \left(\left(0 \le m \land 4 \cdot p \le x\right) \land \left(\neg {(p = 1 \land x = 6)}\right)\right)\right) \land \left({(\exists v, \operatorname{sol}\left(v, m, x\right) \land \operatorname{c}\left(v\right) = -p)} \Leftrightarrow \left(\left(0 \le m \land 4 \cdot p \le x\right) \land \left(\neg {(p = 1 \land x = 6)}\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.second_or_third_coordinate_negative_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exchanging the second and the third coordinate keeps the conditions.

These are Omega.SevenInequalities.second_eq_neg_iff and third_eq_neg_iff.

**Theorem 1.2 (Negative fourth coordinates).**

$${(\forall m, k, x, 1 \le k \Rightarrow \left({(\exists v, \operatorname{sol}\left(v, m, x\right) \land \operatorname{d}\left(v\right) = -k)} \Leftrightarrow \left(\left(\left(k \le m \land 3 \cdot k \le 2 \cdot x\right) \land \left(\neg {(k = 1 \land \left(x = 3 \lor x = 6\right))}\right)\right) \land \left(\neg {(k = 2 \land x = 5)}\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.fourth_coordinate_negative_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three exceptional pairs satisfy both inequalities, but no solution has them.

This is Omega.SevenInequalities.fourth_eq_neg_iff.

**Theorem 1.3 (Which first coordinates and excesses occur).**

$${(\forall m, x, {(\exists v, \operatorname{sol}\left(v, m, x\right))} \Leftrightarrow \left(0 \le m \land \left(\left(x = 0 \lor \left(x = 2 \land 1 \le m\right)\right) \lor 3 \le x\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.solution_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The excess one does not occur, and the excess two needs a positive first coordinate.

This is Omega.SevenInequalities.feasible_iff.

**Theorem 1.4 (When all solutions have nonnegative coordinates).**

$${(\forall m, x, \left({(\exists v, \operatorname{sol}\left(v, m, x\right))} \land {(\forall v, \operatorname{sol}\left(v, m, x\right) \Rightarrow \left(\neg {(\operatorname{neg}\left(v\right))}\right))}\right) \Leftrightarrow \left(0 \le m \land \left(x = 0 \lor \left(\left(m = 0 \lor m = 1\right) \land \left(x = 3 \lor x = 6\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.nonnegative_coordinates_forced_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first condition on the left excludes the pairs for which no solution exists.

This is Omega.SevenInequalities.forces_nonnegative_iff.

**Theorem 1.5 (The solutions of excess three and six).**

$${(\forall v, \operatorname{a}\left(v\right) \le 1 \Rightarrow \left(\left(\left(\operatorname{adm}\left(v\right) \land \operatorname{ex}\left(v\right) = 3\right) \Leftrightarrow \left(0 \le \operatorname{a}\left(v\right) \land \left(v = \operatorname{vec}\left(\operatorname{a}\left(v\right), 1, 0, 0, 0\right) \lor v = \operatorname{vec}\left(\operatorname{a}\left(v\right), 0, 1, 0, 0\right)\right)\right)\right) \land \left(\left(\operatorname{adm}\left(v\right) \land \operatorname{ex}\left(v\right) = 6\right) \Leftrightarrow \left(0 \le \operatorname{a}\left(v\right) \land \left(\left(v = \operatorname{vec}\left(\operatorname{a}\left(v\right), 2, 0, 0, 0\right) \lor v = \operatorname{vec}\left(\operatorname{a}\left(v\right), 1, 1, 0, 0\right)\right) \lor v = \operatorname{vec}\left(\operatorname{a}\left(v\right), 0, 2, 0, 0\right)\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.solutions_of_excess_three_and_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

vec(a, b, c, d, e) is the vector with these coordinates.

These are Omega.SevenInequalities.excess_three_iff and excess_six_iff.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.fourth_coordinate_negative_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.nonnegative_coordinates_forced_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.second_or_third_coordinate_negative_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.solution_exists_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates.solutions_of_excess_three_and_six`
