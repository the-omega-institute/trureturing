# Signed donor and pointer feedback

## Abstract

A bounded donor-pointer feedback loop preserves the record and controls the single-pass error.

**Theorem 1.1 (The pointer reverses with controlled feedback error).**

Lean statement: `D5/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback.signed_pointer_feedback`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback.signed_pointer_feedback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a real Banach space, let a bounded linear map K have norm at most eta, with eta strictly less than one. The donor begins with an arbitrary prescribed input c. In either sector the donor adds the signed feedback from the pointer, and the pointer is the signed image of the donor under K.

Substitution gives the same equation for the donor in both sectors: subtract K squared applied to the donor to recover c. The norm bound makes this operation invertible. Thus both sectors share the unique donor, and their pointers are negatives of each other.

The correction to the single-pass pointer is K squared applied to the exact pointer. Its norm is at most eta cubed times the norm of c divided by one minus eta squared. In the other direction, the norm of the exact pointer is at least the norm of the single-pass pointer divided by one plus eta squared. In particular, a nonzero single-pass pointer stays nonzero.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback.signed_pointer_feedback`
