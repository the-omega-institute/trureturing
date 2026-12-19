# Fixed preparation for one-copy stochastic readout

## Abstract

A trace-weighted fixed preparation realizes the one-copy stochastic law.

**Theorem 1.1 (A positive semidefinite pair defines a completely positive preparation).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive semidefinite matrices E and τ, the linear action on every complex matrix X is X ↦ Tr(EX)τ. For every finite spectator and positive amplified input, the blockwise traces against E form a positive semidefinite spectator matrix. With B the spectator matrix given by B(r,s)=Tr(E X(r,s)), the flattened amplified image is τ⊗B, proving complete positivity.

**Theorem 1.2 (One preparation map realizes the law for every admitted table).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a strictly positive effect E at most the identity and a positive semidefinite output state τ with trace one. Choose one completely positive map acting as X ↦ Tr(EX)τ on all complex matrices. For every real table K, success on all positive semidefinite trace-one inputs means a success trace in (0,1] and the specified normalized squared-entry readout. Success is equivalent to each diagonal column equaling the squared-entry probability vector of τ and each reversed pair of off-diagonal columns summing to twice that vector.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_exists`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout.fixed_preparation_readout`
- Dependency: [D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws](ExactStochasticLaws.md)
