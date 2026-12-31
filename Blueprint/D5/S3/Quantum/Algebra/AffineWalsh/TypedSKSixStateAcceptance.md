# Proof acceptance on the six-state tape

## Abstract

One fixed six-state program checks a typed SK request and verifies its submitted normal form.

**Theorem 1.1 (Load a single canonical request).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.request_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.request_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The request carries the context, term and declared type together with two source budgets and the submitted normal form. The decoder recovers exactly the original request. It checks that the normal-form frame carries the original context. A malformed numerical frame has no decoded request.

**Theorem 1.2 (Stop before evaluation when the check fails).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.check_short_circuit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.check_short_circuit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed program first checks the original input with the checking budget. An error, a rejection or a type mismatch determines the entire result. At that point any replacement evaluator yields the same verdict, even if the replacement has no value. Only a matching affirmative check starts the evaluator on the same input with its independent budget.

**Theorem 1.3 (Read a computed verdict on either controller).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct_at`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a numerical program and input that compute a verdict code, the table and circuit agree at every common budget. If either controller halts, its decision bit is true and its complete tape decodes to that verdict.

**Theorem 1.4 (Find a shared terminal tape for a computed verdict).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness_at`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the numerical program computes a verdict code, a finite common budget takes both physical controllers to the same true halt and complete tape. Decoding that tape recovers the verdict.

**Theorem 1.5 (Read the original acceptance verdict).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every common outer budget the six-state table and its circuit agree. A terminal tape yields the full original acceptance result. Its code distinguishes success, the four errors at either source stage, the two rejections, the declared type mismatch and the complete normal-form mismatch.

**Theorem 1.6 (Use a common finite budget and terminal tape).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each canonical request some finite outer budget gives the same terminal tape for both controllers. That tape yields the original verdict even when a submitted source budget was too small. The existence of this outer budget gives no practical bound on loading the encoded request.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.check_short_circuit`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.request_exact`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_correct_at`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.run_witness_at`
- Dependency: [D5/S0/Rewriting/TypedSKExecutableAcceptance](../../../../S0/Rewriting/TypedSKExecutableAcceptance.md)
- Dependency: [D5/S0/Rewriting/TypedSKRunCode](../../../../S0/Rewriting/TypedSKRunCode.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal](BiTagSixStateUniversal.md)
