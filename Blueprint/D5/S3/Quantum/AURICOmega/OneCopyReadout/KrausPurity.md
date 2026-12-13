# Continuation of normalized squared-entry identities

## Abstract

Continuation of normalized squared-entry identities

**Theorem 1.1 (The readout law extends to Hermitian inputs).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.cross_readout_from_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.cross_readout_from_density` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Clear both purity denominators. Homogeneity gives the identity on positive matrices, and polynomial continuation along positive translates gives the identity on every Hermitian matrix.

**Theorem 1.2 (A changing slot forces uniform purity scaling).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.uniform_purity_from_nonconstant_slot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.uniform_purity_from_nonconstant_slot` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Restrict to a plane on which the classical slot reading varies. Its squared-entry polynomial is independent of the input purity polynomial. The polynomial identity forces the output purity to be proportional to the input purity.

**Theorem 1.3 (Equal Gram magnitudes force common column phases).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

A nonzero reference column and equality in the inner-product bound determine the phase of every other Kraus column.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.cross_readout_from_density`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.uniform_purity_from_nonconstant_slot`
