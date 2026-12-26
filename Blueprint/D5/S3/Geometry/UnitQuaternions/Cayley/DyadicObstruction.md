# Dyadic Cayley Obstruction

## Abstract

Integral three-square shells and a signed Cayley obstruction for exact dyadic input.

**Theorem 1.1 (Integral three-square shells).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.integral_of_sum_three_sq_eq_int`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.integral_of_sum_three_sq_eq_int` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the sum of three dyadic squares is an integer, each of the three coordinates is an integer. Clear a common power-of-two denominator and descend using the divisibility of the three numerators when their square sum is a multiple of four.

**Theorem 1.2 (Exact signed quarter-turn threshold).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.dyadic_chart_quarter_turn_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.dyadic_chart_quarter_turn_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exist two pure dyadic inputs, both with squared norm at most the rational radius bound, whose Cayley lifts differ by right multiplication by the negative third Hamilton basis unit, exactly when the bound is at least one.

Below one, the scalar and third imaginary coordinates of the lifts force the ratio of their denominators and its inverse to be dyadic, both between one half and two. The ratio must be one. The resulting translated dyadic triple has square sum two and third coordinate greater than one, in contradiction with integrality. The negative third basis unit and zero attain the threshold.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.dyadic_chart_quarter_turn_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction.integral_of_sum_three_sq_eq_int`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Cayley/Reachability](Reachability.md)
- Dependency: [D5/S3/QuadraticForms/LegendreThreeSquares](../../../QuadraticForms/LegendreThreeSquares.md)
