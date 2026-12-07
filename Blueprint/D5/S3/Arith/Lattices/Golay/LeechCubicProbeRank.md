# Sixty-six regular probes for the actual cubic Golay Leech rotation

## Abstract

Sixty-six regular probes for the actual cubic Golay Leech rotation

**Definition 1.1 (The four-axis chart).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.axisCoordinates`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.axisCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Work in the rational quadratic algebra with generator s satisfying s squared equals minus three. Put A=(3+s)/4 and B=(1-s)/4. The four axes of each original ordered tetrad have coordinates (A,B), (-B,B), (-B,A), and (-B,-B) in the projected difference frame. The order is the literal Golay order, including (6,5,13,8) and the final tetrad (9,12,21,23).

**Definition 1.2 (The spectral projection).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.blockProjection`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.blockProjection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the actual signed Hadamard block H, the projection is (3I-s(H+I))/6. The cubic block is H/2 and its defect is I-H/2. The difference frame consists of the projected defects of e0-e1 and e2-e3.

**Theorem 1.3 (The chart represents the projected defect).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.four_axis_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.four_axis_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the difference frame by the transpose of the four-axis coordinate table gives the projection times the actual defect matrix. This identity checks all four axes, so the coordinates refer to the actual projected defects rather than an independently chosen coefficient matrix.

**Theorem 1.4 (Spectral identities).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.block_spectral`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.block_spectral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The displayed projection is idempotent. Applying the actual cubic block to it multiplies it by (-1+s)/2. All identities hold in characteristic zero before any complex realization.

**Definition 1.5 (The twelve actual polarizations).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.alphaPreimage`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.alphaPreimage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Polarization 2b is the integer vector 4(e(b,0)-e(b,1)); polarization 2b+1 is 4(e(b,2)-e(b,3)), with e(b,j) the original axis at tetrad(b,j). Their actual real images alpha are formed by applying x minus cubic(x).

**Definition 1.6 (The regular support family).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gammaAxes`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gammaAxes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For t from zero through nine let b=floor(t/2). List e(b,2) when t is even, followed by e(c,0),e(c,1) for b<c<5. For every listed axis j use 4(e(5,0)+j), then append the two anchors 4(e(5,0)+e(5,1)) and 4(e(5,2)+e(5,3)). For t=10 use 4(e(5,2)+e(0,0)). There are 11-t rows at t, hence sixty-six rows. Gamma is the actual cubic defect of this integer preimage.

**Theorem 1.7 (Actual lattice, length, and orthogonality).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_probes`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every alpha and gamma in a regular pair belongs to the original RealLeech lattice, has squared norm twelve for the original dot-over-eight pairing, and pairs to zero with its partner. The preimages have disjoint supports and use exactly the signed short vectors of LeechCubicRotation.short_probe. The proof reuses short_probe and defect_orthogonal, hence the original Golay congruences and the factor-three pairing identity.

**Definition 1.8 (Coordinates in the size-four difference normalization).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.preimageCoordinates`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.preimageCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an integer preimage x, sum the four-axis coordinates times x/4 on each original ordered tetrad. Thus the twelve polarization preimages have unit coordinate vectors. The factor four agrees with the actual polarization normalization.

**Theorem 1.9 (Coordinates from the actual supports).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gamma_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gamma_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the coordinate map to each gamma preimage gives exactly the sum of the coordinate columns of its two actual support axes. The regular coefficient data are therefore derived from the original integer vectors.

**Theorem 1.10 (Alternating coefficients of actual preimages).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.coefficientMatrix_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.coefficientMatrix_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Column (i,r) represents the increasing pair (i,i+1+r). Each matrix entry is the determinant of the two corresponding coordinates of alpha and gamma. The matrix vanishes in column groups strictly greater than its row group, so its group order is lower triangular.

**Definition 1.11 (Exact characteristic-zero lift).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complexLift`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complexLift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Send s to sqrt(3) times the complex imaginary unit through QuadraticAlgebra.lift. Its square is minus three. The eleven diagonal blocks have sizes eleven through one. Explicit rational quadratic inverse certificates are checked by multiplication, then mapped to the complex numbers. No field map to a finite field and no factorial determinant expansion is used.

**Theorem 1.12 (Nonzero complex determinant).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each lifted diagonal block has a right inverse, so its determinant is nonzero. Matrix.BlockTriangular.det_fintype multiplies their determinants; its upper-triangular convention is applied with the reversed group order. This proves the determinant of the actual regular coefficient matrix is nonzero over the complex numbers.

**Theorem 1.13 (Complex rank sixty-six).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex coefficient matrix has rank sixty-six. This is a characteristic-zero result for the explicitly defined regular support family. It is independent of any modular rank computation.

**Theorem 1.14 (Connection to the existing real cubic operator).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_defect_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_defect_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex lift of the literal defect block acting on any real vector equals the complexification of x-cubic(x), at each original ordered tetrad coordinate. The cubic operator is the existing LeechCubicRotation.cubic.

**Theorem 1.15 (Expansion in the actual projected difference frame).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.projected_preimage_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.projected_preimage_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer preimage and every ordered tetrad, its normalized projected defect is the difference frame multiplied by its claimed coordinates. The four-axis identity supplies the expansion for arbitrary integer coordinates, not only the sixty-six selected supports.

**Theorem 1.16 (Nondegenerate complex coordinate frame).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_frame_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_frame_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit two by four left inverse of the local difference frame remains a left inverse after the complex lift. Consequently its two projected defect differences are independent over the complex numbers. The six tetrads are disjoint, so these are genuine projected difference coordinates.

**Theorem 1.17 (The original coordinates are exhausted).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.tetrad_bijective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.tetrad_bijective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map from the six ordered tetrads and their four entries to Fin 24 is bijective. The construction therefore uses every original Golay coordinate exactly once and does not replace the lattice by a direct sum lattice.

**Theorem 1.18 (One current for every regular probe).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.current_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.current_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The last difference-coordinate functional is nonzero on every gamma. Its values are B on complementary-axis rows, 2B on the first anchor, (1+s)/2 on the second anchor, and A on the final row. Explicit inverse identities certify nonvanishing after the complex lift.

**Definition 1.19 (Actual exterior-dual rows).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Cartan coordinate carrier is complex twelve-space, dual to the projected difference coordinates. Each actual integer preimage defines a covector through the established projection chart. Apply exteriorPower.pairingDual to the exterior product of the alpha and gamma covectors. The resulting row evaluates on x wedge y as a(x)b(y)-a(y)b(x). This uses exterior duality; it does not restrict the Leech bilinear pairing to one eigenspace, where that restriction vanishes.

**Theorem 1.20 (The exterior rows give the coefficient matrix).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluating each exterior-dual row on the increasing coordinate wedges gives exactly the lifted regular coefficient matrix. The correspondence uses the determinant formula for exteriorPower.pairingDual, with the actual alpha and gamma preimages.

**Theorem 1.21 (Nondegeneracy of all sixty-six exterior rows).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All sixty-six exterior-dual rows are linearly independent over the complex numbers, since evaluation sends them to the independent rows of the actual coefficient matrix.

**Theorem 1.22 (Uniqueness across all six tetrads).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_coordinates_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_coordinates_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two twelve-coordinate vectors represent the same projected defect in every original ordered tetrad, they are equal. Local frame injectivity and the original tetrad indexing establish uniqueness for the entire chart.

**Definition 1.23 (A basis of the complete exterior dual).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRowBasis`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRowBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exterior square of complex twelve-space has dimension choose(12,2)=66, as does its dual. The sixty-six independent regular rows therefore form a basis of the complete exterior dual.

**Theorem 1.24 (No common invisible exterior vector).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_separate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_separate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every regular row vanishes on an exterior vector if and only if that vector is zero. This follows from the basis of the complete exterior dual. A vertex-algebra realization, its twisted central character, the physical residue convention, normalization by a physical probe factor, and the original sewing map require additional realization bridges and are not supplied by this finite algebraic rank theorem.

**Theorem 1.25 (The actual real defect followed by spectral projection).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_projected_preimage`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_projected_preimage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer preimage, lifting the normalized projected preimage to the complex numbers equals applying the complex spectral projection to the actual real vector castLinear(x)-cubic(castLinear(x)), divided by four. This equality directly connects the characteristic-zero projection chart to the existing cubic operator and the original integer vector.

## References

- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_defect_coordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.actual_probes`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.alphaPreimage`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.axisCoordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.blockProjection`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.block_spectral`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.coefficientMatrix_actual`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complexLift`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_coordinates_unique`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_det_ne_zero`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_frame_injective`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_projected_preimage`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.complex_rank`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.current_ne_zero`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRowBasis`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exteriorRow_coordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_independent`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.exterior_rows_separate`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.four_axis_chart`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gammaAxes`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.gamma_coordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.preimageCoordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.projected_preimage_coordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank.tetrad_bijective`
- Dependency: [D5/S3/Arith/Lattices/Golay/LeechCubicRotation](LeechCubicRotation.md)
