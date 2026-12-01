# Sharp complementary curvature comparison

## Abstract

Sharp scalar and finite matrix comparisons of BKM, SLD and RLD curvature.

The scalar and eigenbasis comparisons occur in the proof of Theory §60.2. https://github.com/the-omega-institute/trureturing-source-theories/blob/1067370d81161070a6edeea43e36401c662a23c0/docs/develop/theory/ORDINARY_PETZ_MARGINAL_NOISE_AND_BOUNDARY_TESTING_CONTINUATION_I.md#60-sharp-complementary-entropy-stability-and-likelihood-estimation

**Theorem 1.1 (Scalar bound for positive eigenvalues).**

Lean statement: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.bkm_le_rld_third_add_sld`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.bkm_le_rld_third_add_sld` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive a and b, the reciprocal of the BKM logarithmic mean is bounded by one third of (a+b)/(2ab) plus two thirds of 2/(a+b). The diagonal case is included. For distinct eigenvalues, the power series in (a-b)/(a+b) bounds the higher even powers by a geometric tail with coefficients at most one third.

**Theorem 1.2 (The scalar coefficient is sharp).**

Lean statement: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.exists_scalar_counterexample_of_lt_third`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.exists_scalar_counterexample_of_lt_third` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c below one third, there are positive a and b with a+b=2 for which the BKM weight exceeds c times the RLD weight plus (1-c) times the SLD weight. The quadratic term of the series gives the strict violation at a sufficiently small positive bias.

**Theorem 1.3 (Finite matrix comparison).**

Lean statement: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_bkm_le_rld_third_add_sld`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_bkm_le_rld_third_add_sld` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive definite reference and a complex matrix direction, sum the scalar comparison against the squared moduli of the direction in the reference eigenbasis. The SLD term is the existing spectral quantum Fisher information.

**Theorem 1.4 (Comparison of the gaps against an RLD bound).**

Lean statement: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_sld_gap_le_bkm_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_sld_gap_le_bkm_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the real number C bounds the symmetrized RLD form from above, the BKM gap against C is at least two thirds of the SLD gap against C. The preparation Schur complement, entropy differentiation, operational channel sharpness and infinite-algebra extensions are separate mathematical obligations.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.bkm_le_rld_third_add_sld`
- Truth anchor: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.exists_scalar_counterexample_of_lt_third`
- Truth anchor: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_bkm_le_rld_third_add_sld`
- Truth anchor: `D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.spectral_sld_gap_le_bkm_gap`
- Dependency: [D5/S3/Quantum/Information/SLDSpectralEnergy](../../Information/SLDSpectralEnergy.md)
- Dependency: [D5/S3/Quantum/Recovery/BKMSpectralVariance](../BKMSpectralVariance.md)
