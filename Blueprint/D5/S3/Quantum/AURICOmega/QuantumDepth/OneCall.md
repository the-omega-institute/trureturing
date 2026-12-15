# One quantum query to a uniform bilateral word

## Abstract

One quantum query to a uniform bilateral word.

**Theorem 1.1 (Every residue pair gives the complete depolarizing channel).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.cosetAction_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.cosetAction_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

The sixteen possible bilateral matrices at fixed residues send the four-level signal to its maximally mixed state. The reference retains its original marginal.

**Theorem 1.2 (A uniform word at any positive depth gives the same channel).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.physical_positive_depth_one_call`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.physical_positive_depth_one_call` (`✓ std3`). ∎

*Citation.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

This average uses the exact independent endpoint laws for the two sides. Its entries are the partial trace of the input divided by four, on the signal diagonal.

**Theorem 1.3 (A single query has equal-prior success one half).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.one_call_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.one_call_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

The two choices of positive depth induce the same output even on a joint state with an arbitrary reference. Consequently any measurement of that output succeeds with probability one half under equal priors. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md).

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.cosetAction_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.one_call_success`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall.physical_positive_depth_one_call`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/CommonProbeFiber](../ProjectiveDepth/CommonProbeFiber.md)
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw](../ProjectiveDepth/UniformSideLaw.md)
