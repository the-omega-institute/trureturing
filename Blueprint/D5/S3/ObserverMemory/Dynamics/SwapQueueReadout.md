# Retained readouts of an old-error queue

## Abstract

A swap queue admits a trace bijection and an exact criterion for recovering visited truth from retained final coordinates.

**Theorem 1.1 (Chronological emissions and the untouched suffix).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.run_trace`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.run_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite address list and an initial queue with at least one word for every visit. At each visit the old error is truth minus the stored gate. The update writes truth plus the incoming head, emits the old error and advances the two frames by the given frame recurrence. In the binary group these sums and differences are XOR.

The final queue is the untouched suffix followed by the emitted words in chronological order. With initial gates fixed, the visited truth and consumed input prefix are in bijection with the emissions and the final visited gates. Each first emission gives truth minus the initial gate. Each later emission is the negative of the incoming word at the preceding visit to that row. Its final gate is truth plus the incoming word at the last visit. These relations allow the input prefix to be reconstructed along each address chain.

**Theorem 1.2 (Exact recovery with retained coordinates).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix initial gates and frames and take a nontrivial additive commutative word group. Allow arbitrary truth and initial queue at the fixed length. A chosen visited truth restriction admits a decoder exactly when, for each chosen row, its first emission is retained or its corresponding final frame and every other emission in that frame are retained.

Number emissions from zero. The frame collecting an emission is the first or second final component according to whether the emission index plus the visit count is even or odd. Retained final gates and untouched suffix coordinates cannot improve the criterion. When a first emission is missing, changing it preserves any retained coordinates if its frame is missing. If the frame is kept and another member is missing, opposite changes at the two missing positions preserve the frame sum. The trace bijection makes these changes realizable with the same final gates and suffix.

**Theorem 1.3 (Complete observation with unknown initial gates).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.unknown_gates`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.unknown_gates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When initial gates are unrestricted, any replacement truth can give the same complete final state. Keep the initial frames and untouched queue suffix, then reconstruct initial gates and a consumed input prefix from the same emissions and final gates using the replacement truth. For a nontrivial group this gives ambiguity at every visited row.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.recovery_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.run_trace`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SwapQueueReadout.unknown_gates`
- Dependency: [D5/S3/ObserverMemory/Dynamics/HiddenQueue](HiddenQueue.md)
