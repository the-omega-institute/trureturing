# Complementary signed matching of a third null axis

## Abstract

Complementary signed matching of a third null axis

**Theorem 1.1 (Original exact two-dimensional orthogonal-axis complement).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.third_axis_automatic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.third_axis_automatic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preserved six-real statement proves that a vector orthogonal to two nonzero orthogonal plane axes is zero. The actual common signed matching theorem directly consumes this original statement.

**Theorem 1.2 (Two orthogonal axes of the same signed parity force the complementary parity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.common_signed_match_third_axis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.common_signed_match_third_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a common signed double transposition, equal eigenvalue, nonzero first coordinates and orthogonality, the two axes span the matching eigenspace. Every vector orthogonal to both carries the opposite eigenvalue.

**Theorem 1.3 (Matching Born cofactors and equal first ratios force the third orthogonal axis into the opposite parity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.actual_born_third_axis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.actual_born_third_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the existing physical Born matching theorem with full rank, normalized spinors, strict paired bounds, matched cofactors and orthogonality. The additional ratio equality identifies the two eigenvalues without selecting a site sign gauge. A third vector orthogonal to both has the opposite signed parity. These are conditional chart constraints.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.actual_born_third_axis`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.common_signed_match_third_axis`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.third_axis_automatic`
- Dependency: [D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity](GaugeInvariantMatchedParity.md)
