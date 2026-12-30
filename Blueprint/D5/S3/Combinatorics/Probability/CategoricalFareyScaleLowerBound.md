# Analytic reciprocal Farey scale obstruction

## Abstract

CategoricalFareyScaleLowerBound

This formalizes the all-large-determinant scale lower bound used in the universal positive-box Farey spectrum. The eight consecutive reciprocal intervals near denominator B are necessary grid constraints for Farey order B when B is at least 201. The native theorem takes their exact literal cross-multiplied grid witnesses as assumptions and proves a strictly larger than three-fifths-square scale, using finite counting and exact integer gcd/lcm inequalities. No numerical enumeration of determinant bounds is used. Connecting these witnesses to the full Farey sequence and assembling the remaining terminal simplex geometry are separate results.

**Theorem 1.1 (Three close divisors forbid a small scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_close_divisors_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_close_divisors_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three distinct divisors in the seven-integer window just below B have pairwise gcd at most six. A literal gcd/lcm product bound then contradicts a positive common multiple at most three fifths of B squared for B at least 201.

**Theorem 1.2 (Eight integer witnesses force three repeated neighbors).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_repeated_neighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_repeated_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an eight-term nondecreasing integer sequence with total spread at most four, the exact telescoping sum bounds the number of strict adjacent increases at four, forcing three distinct equal-neighbor indices.

**Theorem 1.3 (Analytic scale lower bound from eight reciprocal intervals).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.eight_interval_scale_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.eight_interval_scale_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that each closed interval between successive reciprocals 1/(B−i) and 1/(B−i−1), with i from zero to seven, contains a grid point of denominator m. The exact cross-multiplied integer conditions supply the nondecreasing sequence; at any hypothesized small scale its spread is at most four. Each repeated neighbor forces divisibility by its actual shared denominator, and the three-divisor obstruction proves 5m>3B squared.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.eight_interval_scale_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_close_divisors_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_repeated_neighbors`
