# Six-state acceptance of annotated SK proofs

## Abstract

Actual six-state acceptance with an observed terminal tape characterizes annotated SK typing and derivability.

**Theorem 1.1 (The first halt from an agreeing configuration).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_at`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the original six-state table and a configuration. Assume the table and circuit agree at every budget, and that a true halt of the table has a complete tape that reads back the specified verdict. This halt witnesses a budget with a result. Every smaller budget than the least budget with a result is exhausted. At the least budget both runners halt with a true decision bit, the same complete tape, and that verdict.

**Theorem 1.2 (The first actual outcome).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A search through the budgets of the actual table has a result because the fixed acceptance program has a true halting witness. Every earlier budget is exhausted. The first sufficient budget makes both implementations halt with the same complete tape and the original acceptance result.

**Theorem 1.3 (Bind the outcome to its submission).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_request_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_request_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A given request is accepted exactly when its original proof replay accepts. This six-state observation includes the actual halt and the terminal-tape readout.

**Theorem 1.4 (A fixed term and a varying submission).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_iff_type`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_iff_type` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Holding context, annotated term and type fixed, a successful evidence frame, outer budget and terminal tape exist precisely when the term has that type.

**Theorem 1.5 (Quantify the submitted term).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.derives_iff_six_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.derives_iff_six_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hilbert derivability is equivalent to the existence of an annotated term, proof evidence, outer budget and actual successfully observed halt. These quantifiers are over the original request and the full terminal tape.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_iff_type`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_request_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.derives_iff_six_state`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_at`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_spec`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance](TypedSKSixStateAcceptance.md)
