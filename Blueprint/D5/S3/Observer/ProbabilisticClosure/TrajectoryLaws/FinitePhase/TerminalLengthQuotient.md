# Terminal Length Quotient

## Abstract

Finite remaining-read observations lose exactly the terminal obligations, not the active response law.

The source is theorem 31.2 of Recursive Relational Observation: Future Response Sufficiency, continuing the finite two-phase window. A signed carrier consists of two n-coordinate activity vectors and three terminal coordinates. The coordinates distinguish pending bit zero, pending bit one, and delivered. Signed masses are algebraic coordinates, not claims of physical preparation. The finite rate interval and distinctness are exactly those of the previous owner.

**Theorem 1.1 (The finite collapsed carrier).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct rates in the stated interval, equality of the paired activity window and the sum of three terminal coordinates is exactly equality of the two activity mass vectors and equality of the terminal sums. The existing fixed linear inverse supplies the active implication.

**Theorem 1.2 (Two terminal difference directions).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.kernel_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.kernel_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unmarked window of a signed carrier vanishes if and only if the activity block is zero and the terminal triple has form (a,b,-a-b). The two free terminal coordinates express the original pending-zero minus delivered and pending-one minus delivered directions.

**Theorem 1.3 (The signed quotient is onto).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every paired window with an arbitrary real zero-length coordinate has a signed preimage: use the existing active inverse and place the terminal sum at delivered. This is not a statement that arbitrary signed vectors can be prepared by native histories.

**Theorem 1.4 (Exact signed rank).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.signed_window_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.signed_window_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The range of the collapsed linear window is the entire product of the active window and one real terminal coordinate; its real dimension is 2*n+1.

**Theorem 1.5 (The three original terminal transcripts are different).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pending zero and pending one have their respective label at initial index zero and their unique legal Stop at index one; delivered has no further event. Equality of initial visible controls alone forces equality of the terminal labels.

**Theorem 1.6 (Original native terminal transcript).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_native_transcript`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_native_transcript` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every stream, the native drive at a pending cut performs exactly the legal Stop and no paid read. At a delivered cut the positive-index drive is absent. The visible transcript is exactly the deterministic terminal transcript with that label.

**Theorem 1.7 (The original remaining-read count forgets the obligation).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_count`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first delivered index is one in a pending cut and zero in a delivered cut; in both cases the number of Read operations in that prefix is zero.

**Theorem 1.8 (Conditional terminal response law).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_law`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At an initialized legal terminal history, positive finite normalization of the original joint event gives the Dirac measure at its deterministic terminal transcript, independently of the depth posterior.

**Theorem 1.9 (Every terminal projects to length zero).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_length_law`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_length_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Push the original transcript law forward by the existing transcriptCount. All three terminal laws become the same Dirac measure at some zero.

**Theorem 1.10 (Active rows cannot collide with terminal rows).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.active_length_zero_absent`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.active_length_zero_absent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original active read-length law gives zero probability to length zero; each legal stopped word in either active phase is nonempty.

**Theorem 1.11 (Complete actual unmarked fibers).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_terminal_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_terminal_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two legal fourth-segment cuts, equality of unmarked length laws is equivalent to equality of the original transcript laws or both cuts being terminal. The active-active case consumes the prior complete original recovery theorem. This qualitative fiber result does not require finite support.

**Theorem 1.12 (All terminal responses are actually reachable).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_histories_reachable`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_histories_reachable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From one legal third-latched active p cut, append the original zero-return completion word with the specified bit; for delivered append its original legal Stop. All three cuts are attainable in the same installed native interface.

**Theorem 1.13 (Terminal labels are exactly the retained response).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_laws_eq_iff_tag`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_laws_eq_iff_tag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of two original terminal response laws is equivalent to equality of their terminal labels, by equality of the three distinct Dirac transcripts. No old output bit is recovered at delivered.

**Theorem 1.14 (Original Stop0 permission does not descend).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.zero_length_does_not_determine_stop0`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.zero_length_does_not_determine_stop0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reachable pending-zero and pending-one cuts have the same zero-read length law. Native Stop0 is legal at the former and absent at the latter. The absence is not a new zero-cost rejection or read operation.

**Theorem 1.15 (Finite unmarked window suffices).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_finite_window_iff_length_law`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_finite_window_iff_length_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two legal fourth-segment cuts with installed priors supported on one common finite depth embedding, equality of the first n odd, first n even, and zero remaining-read probabilities is equivalent to equality of the full unmarked law. The active case uses the previously proved finite recovery; terminal cases and cross-category exclusion use the exact zero-length probabilities.

**Theorem 1.16 (Actual unmarked fixed linear dimension).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_length_decoder_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_length_decoder_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For one installed positive prior on n known depths, use the 2*n linearly independent actual survival rows and one reachable terminal row. The latter is independent since it alone has unit zero-length coordinate. If any arbitrary history features admit one fixed linear decoder of these actual length probabilities, their dimension k is at least 2*n+1. The finite window itself attains this dimension.

**Theorem 1.17 (Restore the original terminal mark).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_window_iff_transcript`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_window_iff_transcript` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first n odd and n even length probabilities together with the probabilities of each of the three initial visible terminal controls recover the full original transcript law for the common finite support. On active rows all mark probabilities are zero; on a terminal row they form its unit basis vector. This is a readout of the original response, not an installation of another operation.

**Theorem 1.18 (Actual marked fixed linear dimension).**

Lean statement: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_decoder_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_decoder_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same 2*n actual survival rows have a disjoint active block, and all three reachable terminal rows carry distinct unit mark basis vectors. These 2*n+3 rows are independent. Every arbitrary encoding decoded by one fixed linear map into these actual response probabilities needs k at least 2*n+3. The marked window attains it. No nonlinear decoder bound or unknown-support finite decoder is asserted. Affine dimension and an infinite-dimensional rank statement are not part of this finite delivery.

## References

- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.active_length_zero_absent`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_finite_window_iff_length_law`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_length_decoder_lower_bound`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_decoder_lower_bound`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_marked_window_iff_transcript`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.actual_terminal_fibers`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_eq_iff`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.collapsedWindow_surjective`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.kernel_exact`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.signed_window_rank`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_histories_reachable`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_laws_eq_iff_tag`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_length_law`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_native_transcript`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_count`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_injective`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.terminal_transcript_law`
- Truth anchor: `D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient.zero_length_does_not_determine_stop0`
- Dependency: [D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow](TwoPhaseLengthWindow.md)
