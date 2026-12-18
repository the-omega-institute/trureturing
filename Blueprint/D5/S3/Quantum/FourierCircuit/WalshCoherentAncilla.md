# A coherent qubit preserves the strict Walsh prior reversal

## Abstract

A coherent qubit preserves the strict Walsh prior reversal

**Theorem 1.1 (The literal noncommuting block has an exact Helstrom radical).**

Lean statement: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Attach the same label-dependent pure qubit to both classical experiments. Each record block is the weighted difference of the two rank-one projectors. Its determinant is minus the product of the two weights times the squared transverse amplitude. The native eigenvalue formulas certify the sum of absolute eigenvalues, including zero weights.

**Theorem 1.2 (Each experiment gains between zero and half the transverse amplitude).**

Lean statement: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper certificate uses four times the product of the two joint flag weights at most their summed weight squared. Summing the one-sided block bounds over the literal flags yields a bound for the change in the difference of the two scores, not twice that bound.

**Theorem 1.3 (Both strict prior reversals survive in a noncommuting pair).**

Lean statement: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the four-weight Walsh fixture, and attach qubit vectors (1,0) and (16383,256)/16385. The rational transverse amplitude is smaller than twice either classical advantage. The actual label state commutator has a nonzero flag block. Pulling measurements back along a quantum channel would give same-prior score monotonicity, so neither lifted experiment can be simulated from the other by a label-independent quantum channel. Quantum effect and channel assembly are written; no arbitrary noncommuting or diamond-embedding classifier is claimed.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_crossing`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain`
