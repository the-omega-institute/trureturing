# Finite paired-ordinate returns and inertia

## Abstract

Finite paired-ordinate returns and inertia

**Theorem 1.1 (Fixed octant labels throughout each ordinate enclosure).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

Both prime-clock bins are fixed throughout each source row's full error interval. Common reflection sends both labels to their reversed labels.

**Theorem 1.2 (Certified signed octant histogram).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.physical_histogram_matches_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.physical_histogram_matches_certificate` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The signed histogram computed from any choices of ordinates inside the certified enclosures agrees with the certificate, counting both common reflection signs of the first 10,000 records.

**Theorem 1.3 (Negative inertia of the left block).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.left_histogram_negative_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.left_histogram_negative_count` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The averaged left rotation has one strictly negative eigenvalue.

**Theorem 1.4 (Negative inertia of the right block).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.right_histogram_negative_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.right_histogram_negative_count` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The averaged right rotation has one strictly negative eigenvalue.

**Theorem 1.5 (Negative inertia of the joint block).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.joint_histogram_negative_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.joint_histogram_negative_count` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The averaged joint rotation has four strictly negative eigenvalues.

**Theorem 1.6 (Exact finite return differences).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.finite_return_values`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.finite_return_values` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

Draw uniformly from the first 10,000 positive ordinate records within their certified enclosures. Apply a fair common reflection to the two clock labels of each draw, so all 20,000 signed records have equal probability. For two independent draws with replacement, the Bell return increases by 522973/400000000 over the one-draw return. The averaged real-ray return increases by 341/60000000.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.finite_return_values`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.joint_histogram_negative_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.left_histogram_negative_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.physical_histogram_matches_certificate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.right_histogram_negative_count`
- Dependency: [D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns](ReflectionMemoryReturns.md)
- Dependency: [D5/S3/Weil/Pick/DiagonalSignNegativeIndex](../../../Weil/Pick/DiagonalSignNegativeIndex.md)
- Dependency: [D5/S3/Weil/Pick/InvertibleHermitianInertiaPullback](../../../Weil/Pick/InvertibleHermitianInertiaPullback.md)
