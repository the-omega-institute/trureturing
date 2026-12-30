# Finite terminal height thresholds at determinant caps 36 to 200

## Abstract

CategoricalFareyFiniteTerminalArithmetic

This module supplies the exact arithmetic bridge in Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575). The actual twelve group upper-cap, dimension and threshold constants are reused from the finite-scale producer. The finite certificates check the improved coprime-free gcd-one bound and the normalized even and greater-than-two residue thresholds using ordinary kernel reduction. Monotonicity of the normalized quadratic, the exact product cap hW≤B, and the power bound 2^k≤B transfer the certificate to every actual terminal simplex, rather than enumerating geometric ray families.

**Theorem 1.1 (Exact arithmetic bounds for all three normalized height branches).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic.finite_bridge_terminal_arithmetic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic.finite_bridge_terminal_arithmetic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every determinant cap from 36 through 200, a positive normalized maximum W and gcd h obeying the actual product cap, and the actual power bound on kernel dimension, the finite group threshold dominates the required gcd-one conductor, the reflected even height bound, and the general larger-gcd bound. Each finite group certificate bounds every required integer value; the source uses the verified producer threshold and does not assume any terminal simplex or nonnegative scale conclusion.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic.finite_bridge_terminal_arithmetic`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge](CategoricalFareyFiniteScaleBridge.md)
