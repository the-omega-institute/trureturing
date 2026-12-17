# Degenerate quadratic Gauss sums

## Abstract

The square and vanishing of degenerate finite quadratic Gauss sums.

Let H be a finite abelian group, B a symmetric character pairing, and q a quadratic phase taking values of square one in a field of characteristic zero. The radical consists of the elements a for which B(a) is the trivial character.

**Theorem 1.1 (Gauss square on the polar radical).**

Lean statement: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_eq_card_mul_radical_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_eq_card_mul_radical_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Completing the square expresses the square of the zero-background response as the sum of all marked responses. Exchanging the two finite sums and using character orthogonality gives the group order times the phase sum over the radical.

**Theorem 1.2 (Square when the radical phase is trivial).**

Lean statement: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_of_radical_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_of_radical_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the phase is one at every radical element, its squared Gauss sum is the product of the group order and the radical order.

**Theorem 1.3 (Exact Gauss vanishing criterion).**

Lean statement: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_zero_iff_exists_radical_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_zero_iff_exists_radical_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nontrivial phase on a radical element gives a translation which multiplies the Gauss sum by that phase, forcing vanishing. If the phase is trivial on the radical, the square is nonzero in characteristic zero.

For the E8 lattice reduced modulo two, the contraction Gram operator of an integral exterior four-form and its Hodge complement give two quadratic phases whose radicals are the kernels of M and M+I. Their Gauss squares give simultaneous parity constraints on root energies. Applying this finite-group identity to that lattice requires the separate integral lattice and root-class bijection. The present theorems supply the degenerate Gauss identity used in that argument, including the vanishing cases.

## References

- Truth anchor: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_eq_card_mul_radical_sum`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_sq_of_radical_trivial`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare.response_zero_iff_exists_radical_phase`
- Dependency: [D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss](MarkedQuadraticGauss.md)
