# Pure-state probes determine stochastic columns

## Abstract

Pure-state probes determine stochastic columns

**Theorem 1.1 (The purity equals the trace of the square).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.purity_eq_trace_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.purity_eq_trace_square` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

On Hermitian matrices, reverse slots are complex conjugates. Therefore the dot products in the trace give the same squared-entry weights.

**Theorem 1.2 (Singletons and balanced pairs determine column sums).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.rows_agree_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.rows_agree_iff` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Basis states read each diagonal column. Balanced two-label states determine the sum of the two opposite columns. All Hermitian inputs have equal weights on opposite slots.

**Theorem 1.3 (Fixed-state output constrains opposite columns).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.constant_column_conditions`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.constant_column_conditions` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Each diagonal column equals the output readout. Each pair of opposite columns sums to twice that readout.

**Theorem 1.4 (The permutation case allows a two-column block per edge).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.identity_column_conditions`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.identity_column_conditions` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Undo the same monomial permutation on both slot coordinates. Every diagonal column is fixed. Nonnegativity confines each pair of opposite columns to its two slots, and their column sums give the symmetric block.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.constant_column_conditions`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.identity_column_conditions`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.purity_eq_trace_square`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots.rows_agree_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity](KrausPurity.md)
