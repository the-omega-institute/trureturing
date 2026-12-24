# Redraw and replacement of the signal registers

## Abstract

Redraw and replacement of the signal registers.

**Theorem 1.1 (Independent redraw gives the common output).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.redraw_output`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.redraw_output` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

Both signals become maximally mixed and the joint reference marginal is preserved.

**Theorem 1.2 (Replacing the first signal gives the redraw output).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.replace_first_eq_redraw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.replace_first_eq_redraw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

Partial trace removes the first gate. The average action on the surviving signal depolarizes it at every positive depth.

**Theorem 1.3 (The common output is invariant under swapping signals).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

Exchanging the registers gives the corresponding statement for replacing the second signal.

**Theorem 1.4 (The common output absorbs a second replacement).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_replace_again`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_replace_again` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

The second replacement leaves the common output fixed.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_replace_again`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.common_output_swap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.redraw_output`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement.replace_first_eq_redraw`
- Dependency: [D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall](OneCall.md)
