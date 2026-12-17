# Matched recorded histories

## Abstract

A unique terminal matrix for a matched finite recorded history.

<a id="describe-common-output-all-schedules"></a>

**Theorem 1.1 (Common output across legal schedules).**

Lean statement: `D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory.common_output_all_schedules`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory.common_output_all_schedules` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Watrous (2018). *The Theory of Quantum Information*. DOI: [10.1017/9781316848142](https://doi.org/10.1017/9781316848142).

*Commentary.*

Fix two finite quantum port graphs on one event order, a visible-label bijection at each event, and a selected event-indexed record. Use common finite logical coordinates on each cut. Frame matrices are keyed by the cut and its restricted record. After a selected edge, the extended record indexes the next frame.

On an interval of lower cuts, require the specified incoming and all one-step outgoing frames to be isometries for each tested prefix. At each enabled edge compare the Choi matrices of the two actual complete instruments in those frames. Require matched Choi matrices and total left Choi trace equal to the logical input dimension. Every hidden Kraus index remains in its ambient branch. The left frame at the selected terminal record is an isometry, including when the interval has no events.

Let the initial lower cut lie inside a finite terminal lower cut. For each logical input matrix there is a unique unnormalized logical terminal matrix whose two encodings are the actual selected branch outputs along every legal execution. This includes an interval with no events.

The finite lower-set inclusion gives a legal execution. The matched-instrument criterion produces a common logical branch at each edge. The frame restriction identity threads that branch through every execution. The left graph's typed schedule independence equates the left outputs. Multiplying each terminal encoding by the adjoint and the frame cancels its isometry and identifies the logical matrices. The right outputs then use the same matrix.

For terminal effects with the same pullback to the common logical frame, the trace pairing with this matrix gives the same unnormalized recorded-event weight in both charts. In the compatible finite Bell histories of Experiments PRs 3440 and 3449, use the fixed unrotated singlet branch on accepted input |0+⟩. Read the sharp singlet projector on the aligned retained pair with identity on the spectators. The joint singlet-and-click weight is 1/4 in either release order. A native application requires the actual regional embeddings, preparation, complete instruments and effect comparison.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory.common_output_all_schedules`
- Dependency: [D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedFiniteInstrument](MatchedFiniteInstrument.md)
- Dependency: [D5/S3/Quantum/Dynamics/FiniteCausalScheduleProtocol](../FiniteCausalScheduleProtocol.md)
- Narrative reference: [D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory#describe/common-output-all-schedules](MatchedRecordedHistory.md#describe-common-output-all-schedules)
