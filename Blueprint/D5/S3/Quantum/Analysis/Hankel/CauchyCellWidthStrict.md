# Strict trace-norm loss under exponential averaging

## Abstract

Strict trace-norm loss under exponential averaging

**Theorem 1.1 (Strict loss at every circle phase).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.incoming_exponential_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.incoming_exponential_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality would provide a common norming contraction. Continuity transfers the almost-everywhere equality to each recurrence of the balanced phase, where the spectral and Fourier proof excludes it. [Reviewed argument](https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412).

**Theorem 1.2 (The profile strictly decreases on positive widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.profile_strictAntiOn`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.profile_strictAntiOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponential width mixture has a positive weight on the strictly smaller averaged profile whenever the new width is larger.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.incoming_exponential_strict`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict.profile_strictAntiOn`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellBalancedPhase](CauchyCellBalancedPhase.md)
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming](CauchyCellRepeatedNorming.md)
