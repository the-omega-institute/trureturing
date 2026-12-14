# Exact stochastic laws on one input copy

## Abstract

Exact stochastic laws on one input copy

**Theorem 1.1 (Classify the success action and its stochastic columns).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.exact_stochastic_laws`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.exact_stochastic_laws` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Let I be any finite nonempty index set, including dimension one, and let K be column-stochastic on ordered pairs. Let Φ be a completely positive complex-linear map from I-by-I matrices to the same matrix space. For every positive semidefinite trace-one X the success trace of Φ(X) lies in (0,1], and K sends the weights |X_ab|² / Tr(X²) to |Φ(X)_ij|² / Tr(Φ(X)²). These conditions hold exactly in two cases. A scaled monomial action Φ(X)=α U X U† has 0<α≤1. After relabeling by the monomial permutation, each diagonal column is the corresponding basis column. For a≠b, only rows (a,b),(b,a) occur in those two input columns. Their block has diagonal t and off-diagonal 1−t with 0≤t≤1. A fixed-state action Φ(X)=Tr(EX)τ has 0<E≤I and τ positive semidefinite with trace one. Its diagonal columns equal w(τ), and the two columns at (a,b),(b,a) sum to 2w(τ), with w(τ)_ij=|τ_ij|²/Tr(τ²).

**Theorem 1.2 (Realize fixed-state preparation by a CP map).**

Lean statement: `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.fixed_preparation_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.fixed_preparation_exists` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, stochastic maps on a same-dimensional readout*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Its Choi matrix is the Kronecker product of the output density with the transposed positive effect.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.exact_stochastic_laws`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.fixed_preparation_exists`
- Dependency: [D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy](KrausDichotomy.md)
- Dependency: [D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots](OrderedSlots.md)
