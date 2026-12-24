# Finite Kraus branches for squared-entry readings

## Abstract

Finite Kraus branches for squared-entry readings

**Theorem 1.1 (Purity scaling and the exact successful diagonal readout give scaled monomial conjugation).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.scaled_unitary_from_uniform_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.scaled_unitary_from_uniform_purity` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

The diagonal quadratic identities force permutation support. Saturation of the Kraus Gram then makes the operators scalar multiples of the same monomial unitary.

**Theorem 1.2 (Constant normalized readings give one output state).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.fixed_state_on_density_inputs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.fixed_state_on_density_inputs` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Adjust the input mixing weights by inverse success probabilities. The resulting convex family of normalized outputs has constant purity and hence consists of one density.

**Theorem 1.3 (A canonical CP map with exact successful readout has one of two actions).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.completely_positive_readout_dichotomy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.completely_positive_readout_dichotomy` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

The finite Kraus representation supplies the matrix action on each input. The output is scaled monomial conjugation or fixed-state preparation with probability given by an effect.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.completely_positive_readout_dichotomy`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.fixed_state_on_density_inputs`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.scaled_unitary_from_uniform_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity](KrausPurity.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Measurement/DiagonalKrausInstrumentFactorization](../../Measurement/DiagonalKrausInstrumentFactorization.md)
