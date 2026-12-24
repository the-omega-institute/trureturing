# Averaging formal substitutions

## Abstract

The normalized finite averages intertwine the original and diagonal actions.

**Theorem 1.1 (The averaging identity).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/Averaging.average_intertwines`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/Averaging.average_intertwines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Average the substitutions after dividing by their linear coefficients, and average the multipliers separately in each residue after dividing by their constant coefficients. The substitution average has zero constant coefficient and linear coefficient one. Each multiplier average has constant coefficient one.

For a finite group representation by common substitutions and block multipliers, left translation reindexes both sums. The original action followed by the averages equals the averages followed by the action of the original linear and constant coefficients.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/Averaging.average_intertwines`
