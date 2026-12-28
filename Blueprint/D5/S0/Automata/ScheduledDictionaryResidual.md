# Finite Mealy reporting is equivalent to effective ultimate periodicity

## Abstract

Exact residual minimization for absolute-time scheduled binary dictionaries

**Theorem 1.1 (Future output residuals equal exactly on the short table and effective clock tail).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.residual_eq_iff_signature`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.residual_eq_iff_signature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive window width D, a history is encoded by its output on every continuation of length 1 through D minus 1, and the infinite sequence of effective full-window tables starting D steps later. Different short entries are witnessed by their literal continuation. A different long entry is witnessed by a string consisting of arbitrary padding and its D-bit window. Conversely, every nonempty continuation is short or its final D bits erase all earlier history.

**Theorem 1.2 (Transition correctness is exactly correctness of every emitted trace).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.correct_iff_actual_trace`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.correct_iff_actual_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed-start total binary Mealy carrier reads one bit and emits one output per transition. Equality of its report after any history and next bit with the literal target is equivalent to equality of the entire machine output trace with the target trace on every binary word. No report already emitted by a history is counted as future output.

**Theorem 1.3 (Every finite correct reporter needs at least one state per reached signature).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.signature_card_le_every_reporter`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.signature_card_le_every_reporter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal reached machine states have equal future residuals. Every reached residual has a representative history; mapping canonical residuals to the states reached by those representatives is injective in every correct finite reporter. The explicit signature equivalence transfers this lower bound to signatures, independent of the machine having unreachable states.

**Theorem 1.4 (The canonical residual quotient attains the signature state count).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.exists_exact_signature_card`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.exists_exact_signature_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Appending a bit defines a well-defined transition on reached residuals and its immediate output depends only on that residual. Under ultimate periodicity the quotient is finite, globally correct and has exactly the cardinality of the reached signature set. Together with the universal lower bound this gives the exact optimum, not merely a state upper bound.

**Theorem 1.5 (An effective window clock admits a finite reporter exactly when ultimately periodic).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.finiteReporter_iff_ultimatelyPeriodic`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.finiteReporter_iff_ultimatelyPeriodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive-width window reporter, finitely many machine states force two all-zero histories of different lengths to reach the same state and hence have equal effective tails; their length difference is an eventual positive period. Conversely a periodic tail has finitely many possible shifts, and bounded suffix memories form a finite set. Their combination determines every future residual even when the output type is infinite. Startup reports are retained in the exact residual signature.

**Theorem 1.6 (The literal overlapping dictionary needs only its effective full-window clock).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.dictionary_finite_iff_effective_periodic`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.dictionary_finite_iff_effective_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite dictionary of nonempty binary patterns of length at most D and arbitrary absolute-time finite label-set schedules, union all scheduled labels from matching suffix patterns at each input bit. This literal reporter has a finite exact machine precisely when its union-valued effective tables on D-bit words have a common eventual period. Labels may coincide, matches may overlap, and no finite label-universe assumption is imposed. This is not the separate purely periodic single-pattern numerical formula or an unrestricted DFA separator bound.

**Theorem 1.7 (A longer pattern's raw schedule can be invisible under label union).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_hidden`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_hidden` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pattern 0 always emits the sole label, while pattern 10 has arbitrary binary scheduling of the same label. Every match of 10 is also a match of 0. Thus the time-varying longer-pattern raw schedule is hidden from the reported label union.

**Theorem 1.8 (Arbitrary hidden raw scheduling does not prevent finite exact reporting).**

Lean statement: `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_finite`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every raw bit schedule of pattern 10 in the preceding two-pattern dictionary, the effective output table is time independent and there is a finite correct reporter. The raw bits remain directly recoverable from the longer pattern's own schedule declaration. Ultimate periodicity of the raw schedule is therefore not required.

## References

- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.correct_iff_actual_trace`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.dictionary_finite_iff_effective_periodic`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.exists_exact_signature_card`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.finiteReporter_iff_ultimatelyPeriodic`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_finite`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.redundant_schedule_hidden`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.residual_eq_iff_signature`
- Truth anchor: `D5/S0/Automata/ScheduledDictionaryResidual.signature_card_le_every_reporter`
