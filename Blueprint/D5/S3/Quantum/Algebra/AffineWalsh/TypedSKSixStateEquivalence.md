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

For a concrete request let A be atom 0. Use the empty context and submit the annotated identity on A with declared type A → A. Submit that same term as its normal form, with checking budget 222529 and normalization budget 155971. The original acceptance implementation returns acceptance, encoded by 0. Keeping all other fields fixed, declaring A instead gives type-result mismatch (6). Submitting variable 0 as the normal form gives normal-form mismatch (12). Using checking budget 222528 gives checking exhaustion (1). Using normalization budget 155970 gives normalization exhaustion (7). The accepted request witnesses derivability of A → A. Each rejection concerns its modified submission.

For each of the five requests, take its own least six-state halting budget. At that budget and every larger one, the original table and circuit halt with a true machine bit and the same complete tape. The output on that tape gives the verdict above. Every smaller outer budget is exhausted. The inner checking and normalization budgets measure their own machines. The full outer trajectories are given by symbolic proofs. The Q6 window audit independently checked finite prefixes of all five runs.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_iff_type`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.accepts_request_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.derives_iff_six_state`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_at`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.first_budget_spec`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance](TypedSKSixStateAcceptance.md)
