# Exact normalized terminal heights for determinant caps eight to thirty-five

## Abstract

CategoricalFareySmallTerminalArithmetic

This finite arithmetic certificate completes the small terminal height estimates in Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575). The actual smallThreshold and smallDenCap functions are imported from the native small scale producer. For every possible dimension at these caps and every admissible pair of positive integer normalized gcd and maximum denominator, the dependent finite index bounds check the exact three conductor estimates using ordinary kernel reduction. The actual dimension bound and product bound instantiate those certificates, including the improved divided-row half cap and the dimension-two cap-eight exception.

**Theorem 1.1 (Every actual small normalized height lies below its finite group threshold).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic.small_terminal_arithmetic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic.small_terminal_arithmetic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite certificates quantify only over actual allowed dimensions and product-bounded positive gcd and maximum-denominator pairs. For any scale at least the verified small threshold, the gcd-one improved coin bound, reflected even bound and larger-gcd bound follow in the original integer inequalities. No arbitrary geometric simplex or target is enumerated or assumed.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic.small_terminal_arithmetic`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareySmallScale](../CategoricalFareySmallScale.md)
