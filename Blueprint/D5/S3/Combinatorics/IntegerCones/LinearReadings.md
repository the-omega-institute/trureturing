# Linear readings that determine an integer vector

## Abstract

Eight integer rows span the vectors with one parity condition, and five is the least number and 29 the least cost of tabulated rows that determine a solution.

For an integer vector v = (a, b, c, d, e) let read(i, v) be its product with the row i of a fixed table of seventeen integer rows. The first eight rows are called cyclic. adm(v) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative, and separates(l) that two such vectors with equal readings for the rows in the list l are equal.

five(v) consists of the readings a, e, a + d, b + c and b + d + e, inverse(y) is the vector with these five readings y, and cost(l) adds given natural costs of the rows in l. cyc(k) is the combination of the eight cyclic rows with the integer coefficients k, half is the vector (1, 1, 1, 0, 1), and even(m) says that the integer m is even. The functions a, b, c and e give the coordinates of a vector.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The span of the cyclic rows).**

$${(\forall v, {(\exists k, v = \operatorname{cyc}\left(k\right))} \Leftrightarrow \operatorname{even}\left(\operatorname{a}\left(v\right) + \operatorname{b}\left(v\right) + \operatorname{c}\left(v\right) + \operatorname{e}\left(v\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.cyclic_rows_span_iff_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients k may be negative.

This is Omega.SevenInequalities.cyclic_span_iff.

**Theorem 1.2 (Vectors with divisible cyclic readings).**

$${(\forall q, v, {(\forall i, \operatorname{cyclic}\left(i\right) \Rightarrow {(\exists m, \operatorname{read}\left(i, v\right) = q \cdot m)})} \Leftrightarrow \left({(\exists w, v = q \cdot w)} \lor {(\exists w, 2 \cdot v = q \cdot \left(2 \cdot w + half\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.integer_cyclic_readings_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q different from zero this describes the rational vectors v/q with integer cyclic readings.

This is Omega.SevenInequalities.divides_cyclic_readings_iff.

**Theorem 1.3 (Which arrays are cyclic readings).**

$${(\forall y, {(\exists v, {(\forall i, \operatorname{cyclic}\left(i\right) \Rightarrow \operatorname{read}\left(i, v\right) = \operatorname{y}\left(i\right))})} \Leftrightarrow \left(\left(\left(\operatorname{even}\left(\operatorname{y}\left(2\right) - \operatorname{y}\left(6\right)\right) \land \operatorname{y}\left(1\right) = \operatorname{y}\left(6\right) + 2 \cdot \operatorname{y}\left(7\right) + 2 \cdot \operatorname{y}\left(8\right)\right) \land \operatorname{y}\left(3\right) = \operatorname{y}\left(1\right) - \operatorname{y}\left(2\right)\right) \land \operatorname{y}\left(4\right) = \operatorname{y}\left(1\right) - 2 \cdot \operatorname{y}\left(5\right)\right))} \land {(\forall v, w, {(\forall i, \operatorname{cyclic}\left(i\right) \Rightarrow \operatorname{read}\left(i, v\right) = \operatorname{read}\left(i, w\right))} \Rightarrow v = w)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.cyclic_arrays_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index i runs over the eight cyclic rows.

These are Omega.SevenInequalities.cyclic_readings_iff and cyclic_readings_injective.

**Theorem 1.4 (Five readings with an integer inverse).**

$${(\forall y, \operatorname{five}\left(\operatorname{inverse}\left(y\right)\right) = y \land {(\forall v, \operatorname{five}\left(v\right) = y \Rightarrow v = \operatorname{inverse}\left(y\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.five_readings_integer_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse uses sums and differences of the readings only.

This is Omega.SevenInequalities.fiveReadings_bijective.

**Theorem 1.5 (Fewer than five readings are not enough).**

$${(\forall l, \operatorname{length}\left(l\right) < 5 \Rightarrow {(\exists v, w, \left(\left(\operatorname{adm}\left(v\right) \land \operatorname{adm}\left(w\right)\right) \land v \ne w\right) \land {(\forall r, \operatorname{member}\left(r, l\right) \Rightarrow \operatorname{dot}\left(r, v\right) = \operatorname{dot}\left(r, w\right))})})} \land {(\forall l, \operatorname{separates}\left(l\right) \Rightarrow 5 \le \operatorname{length}\left(l\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.fewer_than_five_readings_fail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rows in l are arbitrary integer vectors, and dot(r, v) is the product of r and v.

These are Omega.SevenInequalities.indistinguishable_of_length_lt_five and five_le_length_of_separates.

**Theorem 1.6 (The least total cost).**

$$\left({(\forall l, \operatorname{separates}\left(l\right) \Rightarrow 29 \le \operatorname{cost}\left(l\right))} \land \operatorname{separates}\left(chosen\right)\right) \land \operatorname{cost}\left(chosen\right) = 29$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerCones/LinearReadings.least_total_cost_is_twenty_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

chosen is the list of the five rows with the readings a, e, a + d, b + c and b + d + e. A row that occurs twice in l is paid twice.

These are Omega.SevenInequalities.cost_ge_of_separates and fiveReadings_optimal.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.cyclic_arrays_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.cyclic_rows_span_iff_even`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.fewer_than_five_readings_fail`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.five_readings_integer_inverse`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.integer_cyclic_readings_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerCones/LinearReadings.least_total_cost_is_twenty_nine`
