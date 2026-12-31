# Universal sharp qutrit incoherent Kraus upper bounds

## Abstract

QutritKrausUpper

The remaining upper-bound part of Qiao et al.'s 2020 qutrit question is proved here natively. Every finite arbitrary-width incoherent Kraus representation admits another of at most twenty-seven factors, and every strictly incoherent representation admits another of at most twelve factors, with exactly the same actual Choi matrix. The matching physical lower witnesses are proved in the companion modules. The proof does not assume a minimum with any rank property: actual feasibility and compactness supply the minimum, and the PSD overlap-transfer theorem forces block ranks.

**Theorem 1.1 (Actual Kraus representations give feasible support-block families).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_of_kraus`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_of_kraus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original arbitrary finite factor family is grouped into actual support Gram blocks with PSD entries and exactly the original Choi matrix.

**Theorem 1.2 (Actual factor fiber is compact).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.factorFiber_compact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.factorFiber_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each Gram factor coordinate has squared norm bounded by a fixed diagonal Choi entry, and the Choi condition is continuous and closed, yielding compactness inside a product of closed balls.

**Theorem 1.3 (Positive-semidefinite support-block allocations are compact).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_compact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entire feasible block set is the continuous Gram image of the actual compact factor fiber by spectral factorization.

**Theorem 1.4 (An actual global diagonal-cost minimizer exists).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.exists_minimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.exists_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Continuous diagonal cost attains a global minimum on every nonempty feasible compact block family.

**Theorem 1.5 (A true PSD overlap transfer cannot decrease the minimum).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.minimizer_forbids_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.minimizer_forbids_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shared supported outer product can be subtracted and added to the neighboring actual PSD blocks without changing their Choi sum; strict diagonal price drop makes the objective smaller and yields a contradiction.

**Theorem 1.6 (Every feasible IO support family admits rank-one blocks).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_low_rank_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_low_rank_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual twenty-seven Hamming-neighbor supports and literal strictly decreasing overlap prices force every block of the minimum to have rank at most one.

**Theorem 1.7 (Every feasible SIO permutation family admits rank-two blocks).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_low_rank_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_low_rank_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six literal permutation supports and selected distinct incoming/outgoing costs force all blocks of the strict minimum to have rank at most two.

**Theorem 1.8 (Exact spectral repacking preserves the Choi matrix and counts nonzero ranks).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.bounded_support_repack`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.bounded_support_repack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero-eigenvalue factors of the actual PSD blocks form a dependent finite set whose cardinal is the sum of block ranks and whose Gram sum is exactly unchanged.

**Theorem 1.9 (Universal qutrit IO Kraus upper bound twenty-seven).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_universal_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_universal_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary finite family of actual incoherent factors can be replaced by a finite family of at most twenty-seven actual incoherent factors with identical Choi matrix.

**Theorem 1.10 (Universal qutrit SIO Kraus upper bound twelve).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_universal_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_universal_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary finite family of actual strictly incoherent factors can be replaced by at most twelve actual strictly incoherent factors with identical Choi matrix.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.bounded_support_repack`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.exists_minimizer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.factorFiber_compact`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_compact`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_of_kraus`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_low_rank_blocks`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_universal_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.minimizer_forbids_transfer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_low_rank_blocks`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_universal_upper`
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport](QutritKrausSupport.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer](QutritPSDTransfer.md)
