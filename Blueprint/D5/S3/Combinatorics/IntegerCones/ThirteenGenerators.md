# Seventeen inequalities on five integers and thirteen generators

## Abstract

Seventeen linear inequalities on five integers follow from seven independent ones, and the integer solutions are the sums of exactly thirteen indecomposable vectors.

For an integer vector x = (a, b, c, d, e) let read(i, x) be its product with the row i of a fixed table of seventeen integer rows, and let ord(x) = a + 3b + 3c + 4d + 5e be the first of these readings. adm(x) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative. cond(j, x) is one of these seven numbers.

atom(i) is one of the vectors e1 = (1,0,0,0,0), e3 = (0,1,0,0,0), e3b = (0,0,1,0,0), e4 = (0,0,0,1,0), e5 = (0,0,0,0,1), t = (1,1,1,-1,0), u = (0,-1,1,1,0), ub = (0,1,-1,1,0), v = (0,-1,1,0,1), vb = (0,1,-1,0,1), w = (1,1,0,-1,1), wb = (1,0,1,-1,1) and z = (2,1,1,-2,1). comb(n) is their sum with the natural multiplicities n(i), and neg(x) says that some coordinate of x is negative. a(x) and e(x) are the first and the last coordinate of x.

The origin of the seventeen rows plays no part in the statements. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Seven of the seventeen conditions suffice).**

$${(\forall x, {(\forall i, 0 \le \operatorname{read}\left(i, x\right))} \Leftrightarrow \operatorname{adm}\left(x\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.seventeen_readings_iff_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The seven readings are among the seventeen.

This is Omega.SevenInequalities.readings_nonneg_iff.

**Theorem 1.2 (None of the seven conditions can be dropped).**

$${(\forall j, {(\exists x, \operatorname{cond}\left(j, x\right) = -1 \land {(\forall k, k \ne j \Rightarrow 0 \le \operatorname{cond}\left(k, x\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.seven_conditions_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

So no six of the seven conditions imply the remaining one.

This is Omega.SevenInequalities.basic_irredundant.

**Theorem 1.3 (The solutions are the sums of thirteen vectors).**

$$\left({(\forall x, \operatorname{adm}\left(x\right) \Leftrightarrow {(\exists n, x = \operatorname{comb}\left(n\right))})} \land {(\forall x, \operatorname{adm}\left(x\right) \Rightarrow \operatorname{comb}\left(\operatorname{mult}\left(x\right)\right) = x)}\right) \land {(\exists n, m, \operatorname{comb}\left(n\right) = \operatorname{comb}\left(m\right) \land \operatorname{n}\left(e4\right) \ne \operatorname{m}\left(e4\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.admissible_iff_sum_of_thirteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

mult(x) is an explicit list of thirteen multiplicities computed from the coordinates of x.

These are Omega.SevenInequalities.admissible_iff_combination, combination_multiplicity and combination_not_injective.

**Theorem 1.4 (The thirteen vectors are the indecomposable solutions and lie in every generating set).**

$${(\forall x, \operatorname{indec}\left(x\right) \Leftrightarrow {(\exists i, x = \operatorname{atom}\left(i\right))})} \land {(\forall S, \left({(\forall x, \operatorname{member}\left(x, S\right) \Rightarrow \operatorname{adm}\left(x\right))} \land {(\forall x, \operatorname{adm}\left(x\right) \Rightarrow {(\exists l, \operatorname{within}\left(l, S\right) \land x = \operatorname{total}\left(l\right))})}\right) \Rightarrow {(\forall i, \operatorname{member}\left(\operatorname{atom}\left(i\right), S\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.thirteen_are_the_indecomposables` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

indec(x) says that x is a nonzero solution that is not a sum of two nonzero solutions, within(l, S) that all entries of the list l belong to S, and total(l) is their sum. With the previous theorem this makes the thirteen vectors the unique smallest generating set.

These are Omega.SevenInequalities.indecomposable_iff_atom and atom_mem_generating_set.

**Theorem 1.5 (The solutions of low order).**

$${(\forall x, \left(\left(\left(\operatorname{adm}\left(x\right) \land \operatorname{ord}\left(x\right) \le 2\right) \Rightarrow x = \operatorname{ord}\left(x\right) \cdot \operatorname{atom}\left(e1\right)\right) \land \left(\left(\operatorname{adm}\left(x\right) \land \operatorname{ord}\left(x\right) = 3\right) \Leftrightarrow \left(\left(\left(x = 3 \cdot \operatorname{atom}\left(e1\right) \lor x = \operatorname{atom}\left(e3\right)\right) \lor x = \operatorname{atom}\left(e3b\right)\right) \lor x = \operatorname{atom}\left(t\right)\right)\right)\right) \land \left(\left(\left(\operatorname{adm}\left(x\right) \land \operatorname{neg}\left(x\right)\right) \land \operatorname{ord}\left(x\right) \le 4\right) \Leftrightarrow \left(\left(\left(x = \operatorname{atom}\left(t\right) \lor x = \operatorname{atom}\left(t\right) + \operatorname{atom}\left(e1\right)\right) \lor x = \operatorname{atom}\left(u\right)\right) \lor x = \operatorname{atom}\left(ub\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_of_low_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The clauses concern the orders up to two, the order three, and the solutions of order at most four with a negative coordinate.

These are Omega.SevenInequalities.eq_of_order_le_two, order_three_iff and negative_of_order_le_four_iff.

**Theorem 1.6 (The solutions with first coordinate zero).**

$${(\forall x, \left(\left(\operatorname{adm}\left(x\right) \land \operatorname{a}\left(x\right) = 0\right) \Leftrightarrow {(\exists n, \left(\left(\left(\left(x = \operatorname{comb}\left(n\right) \land \operatorname{n}\left(e1\right) = 0\right) \land \operatorname{n}\left(t\right) = 0\right) \land \operatorname{n}\left(w\right) = 0\right) \land \operatorname{n}\left(wb\right) = 0\right) \land \operatorname{n}\left(z\right) = 0)}\right) \land \left(\left(\left(\operatorname{adm}\left(x\right) \land \operatorname{a}\left(x\right) = 0\right) \land \operatorname{neg}\left(x\right)\right) \Rightarrow \left(4 \le \operatorname{ord}\left(x\right) \land \left(\operatorname{ord}\left(x\right) = 4 \Leftrightarrow \left(x = \operatorname{atom}\left(u\right) \lor x = \operatorname{atom}\left(ub\right)\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_with_first_coordinate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

These are the sums of the remaining eight vectors.

These are Omega.SevenInequalities.first_zero_iff and order_of_negative_of_first_zero.

**Theorem 1.7 (The solutions with last coordinate zero).**

$${(\forall x, \left(\operatorname{adm}\left(x\right) \land \operatorname{e}\left(x\right) = 0\right) \Leftrightarrow {(\exists n, \left(\left(\left(\left(\left(x = \operatorname{comb}\left(n\right) \land \operatorname{n}\left(e5\right) = 0\right) \land \operatorname{n}\left(v\right) = 0\right) \land \operatorname{n}\left(vb\right) = 0\right) \land \operatorname{n}\left(w\right) = 0\right) \land \operatorname{n}\left(wb\right) = 0\right) \land \operatorname{n}\left(z\right) = 0)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_with_last_coordinate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

These are the sums of the remaining seven vectors.

This is Omega.SevenInequalities.last_zero_iff.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.admissible_iff_sum_of_thirteen`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.seven_conditions_independent`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.seventeen_readings_iff_seven`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_of_low_order`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_with_first_coordinate_zero`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.solutions_with_last_coordinate_zero`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/ThirteenGenerators.thirteen_are_the_indecomposables`
