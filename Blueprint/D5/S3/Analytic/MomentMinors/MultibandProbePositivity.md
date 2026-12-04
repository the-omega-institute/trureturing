# Finite positivity of multiband autocorrelation probes

## Abstract

Bounded integer gap patterns decide positivity of multiband autocorrelations at a fixed number of real probes.

**Definition 1.1 (Integer section of the band coefficients).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.sectionMatrix`

*Formalization.* `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.sectionMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At integer positions m, the entry in row i and column j is the band coefficient at m(j) minus m(i).

**Definition 1.2 (The normalized multiband kernel).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.kernel`

*Formalization.* `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum translates of the generator autocorrelation over integer band indices from minus q to q, weighted by the band coefficients. The coefficient at index l multiplies the autocorrelation at lag s minus lL. Divide by the squared L2 norm of the generator.

**Definition 1.3 (The real probe matrix).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.gram`

*Formalization.* `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.gram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the multiband kernel at the column probe position minus the row probe position.

**Theorem 1.4 (Bounded gap tests for every real probe tuple).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.all_probes_posSemidef_iff_bounded_patterns`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.all_probes_posSemidef_iff_bounded_patterns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive band separation L, a nonzero square-integrable generator essentially supported in an interval shorter than L, and a positive probe count n. Let q be a nonnegative integer. The finitely supported band coefficients vanish outside integer indices from minus q to q, with the coefficient at the negative index conjugate to the coefficient at the positive index. Every real n-probe matrix is positive semidefinite exactly when each n-position integer section starting at zero with consecutive gaps from 1 through q+1 is positive semidefinite. The central coefficient is real. Either positivity condition forces it to be nonnegative.

For necessity, place the real probes at the tested integer positions times L. The autocorrelation vanishes at every nonzero integer multiple of L, so the matrix reads the coefficients exactly.

For sufficiency, sum the probe translates with arbitrary complex weights and decompose the quadratic form into fibers modulo L. Each translated generator occupies at most one site in a fiber, so its sum occupies at most n sites, including when some probes coincide. Pad any smaller section to n sites. Cap each consecutive gap at q+1, so every affected entry remains zero and every within-band difference is preserved. The translated and capped tuple has the tested positivity. Restrict its matrix to the originally occupied sites. The transpose of this principal submatrix gives the fiber quadratic form with the chosen autocorrelation convention. The integral of these forms is nonnegative.

The test covers a fixed finite probe count. A stationary determinantal point-process interpretation also requires an occupation density between zero and one almost everywhere and the appropriate local trace-class property.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.all_probes_posSemidef_iff_bounded_patterns`
- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.gram`
- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.kernel`
- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandProbePositivity.sectionMatrix`
- Dependency: [D5/S3/Analytic/MomentMinors/ThreeBandProbePositivity](ThreeBandProbePositivity.md)
