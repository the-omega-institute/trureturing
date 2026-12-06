# Four records in two pairs

## Abstract

How much environmental Hilbert space do six clock visibilities require?

**Definition 1.1 (Measured records).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Realizable`

*Formalization.* `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Realizable` (`✓ std3`).

*Citation.* Ernesto F. Galvão; Daniel J. Brod (2020). *Quantum and classical bounds for two-state overlaps*. DOI: [10.1103/PhysRevA.101.062110](https://doi.org/10.1103/PhysRevA.101.062110). URL: <https://arxiv.org/abs/1902.11039v3>.

*Commentary.*

The columns of a complex d-by-four matrix are the four conditional environment vectors. The unit diagonal of their Gram matrix normalizes every column. Each of the two within-pair overlaps has magnitude s and each of the four cross-pair overlaps has magnitude t. Their complex phases are free. Galvão and Brod bound overlaps of pure states from measured pairs. The present calculation specifies the least dimension for these four records.

**Definition 1.2 (Dimension thresholds).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Allowed`

*Formalization.* `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Allowed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both magnitudes lie in [0,1]. In dimension zero there are no unit vectors. In dimension one all magnitudes must be one. In dimension two either s=1 or 2t²=1+s² or 2t²=1−s². In dimension three both 1−s≤2t and 2t²≤1+s² must hold. Every dimension at least four requires only the upper inequality.

**Theorem 1.3 (Exact attainability).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.visibility_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.visibility_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural dimension and all real s,t the conditions are equivalent to existence of the four records. Testing the positive matrix of squared overlaps on (1,1,−1,−1) gives the global upper bound. Four vectors in three dimensions have singular Gram matrix, so strict diagonal dominance excludes s+2t<1. In two dimensions the real Bloch vectors have Gram matrix of rank at most three. Its determinant factors into a squared within-pair difference and the two qubit branch factors. For the converse each pair uses a common and an opposite component, with a relative imaginary phase between the pairs. Rotating these components into independent axes preserves both within-pair magnitudes and continuously sets the cross magnitude. At s=0 the overlaps t=0, 1/2 and 1/√2 require four, three and two dimensions respectively. For a calibrated factor 0<r≤1 on cross pairs, observing a common visibility s asks for t=s/r. Thus every residual environment obeys s≤r/√(2−r²), and the bound is attainable. Fixing positive real phases imposes another constraint. Four records span at most four dimensions even in an infinite ambient Hilbert space.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Allowed`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.Realizable`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.visibility_iff`
