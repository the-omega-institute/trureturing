# Continuation of normalized squared-entry identities

## Abstract

Continuation of normalized squared-entry identities

**Theorem 1.1 (The cleared squared-entry identity extends to Hermitian inputs).**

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

**Theorem 1.3 (The Gram diagonal and one reference column determine the phases).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The manuscript reaches the classification through a rank-one Choi matrix. This Lean proof uses a different intermediate statement. The common Gram diagonal fixes the norms. When the reference is zero, all columns vanish and every phase can be one. For a nonzero reference, the reference column saturates the Cauchy–Schwarz inequality. Mathlib’s norm_inner_eq_norm_iff gives proportionality to the nonzero reference vector. Equality of norms gives unit phases.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.cross_readout_from_density`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.entry_phases_of_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.uniform_purity_from_nonconstant_slot`
