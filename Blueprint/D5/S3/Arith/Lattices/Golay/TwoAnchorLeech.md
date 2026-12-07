# Uniform reconstruction in the actual six Golay tetrads

## Abstract

Uniform reconstruction in the actual six Golay tetrads

**Definition 1.1 (The literal original support formula).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.supports`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.supports` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ordered tetrads are those of LeechCubicRotation, including (6,5,13,8) and the final tetrad (9,12,21,23). In group t<10, the nonterminal rows add the final tetrad's axis zero to axis two of the current frame when t is even, then to axes zero and one of each later nonterminal frame. The two anchor rows are the final tetrad's axis pairs (0,1) and (2,3). Group ten uses final axis two and first-frame axis zero. Each preimage is four times the sum of the two literal support axes.

**Theorem 1.2 (The typed indexing is exact).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.literal_bijective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.literal_bijective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit map from the uniform typed index at m=6 to pairs (t,k), with 0<=t<11 and 0<=k<11-t, is bijective. Anchor offsets are 9-t+k; the even singleton has offset zero; later-frame pair offsets are 2c+k-t-1. Thus every literal row and exterior column occurs exactly once.

**Theorem 1.3 (Coordinates from actual integer preimages).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.gamma_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.gamma_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate of the actual integer short vector, computed in the original tetrads and divided by four, equals the sum of the two supported four-axis chart coordinates. The coefficient algebra is the rational quadratic algebra with s squared equal to minus three, with a=(3+s)/4 and b=(1-s)/4.

**Theorem 1.4 (Actual alternating coefficients).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.coefficient_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.coefficient_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each coefficient is the two by two alternating determinant of the actual polarization and supported short-vector coordinates. This is the exterior coefficient convention e_t wedge gamma, with increasing exterior columns.

**Theorem 1.5 (An exact specialization check).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.forward_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.forward_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every typed row and column at m=6, applying the uniform forward map to the column's unit vector equals the literal support coefficient after the explicit reindexing. Lean checks these finite forward coefficients directly. No matrix identity is assumed and no stored sixty-six-row inverse is used.

**Theorem 1.6 (The chart belongs to the actual cubic defect).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.axis_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.axis_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projection is (3I-s(H+I))/6 for the existing literal Hadamard block H. The difference frame comprises projected defects of the first and last pairs of axes. Multiplying it by the transpose of the four-axis chart equals projection times (I-H/2). This checks all four axes and ties the coordinate chart to the existing cubic operator.

**Theorem 1.7 (Actual lattice vectors and orthogonality).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_probes`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The defect images of each actual polarization and supported short vector belong to the original RealLeech lattice, have squared norm twelve in its dot-over-eight pairing, and are orthogonal. The proof reuses LeechCubicRotation.short_probe and defect_orthogonal, with kernel-checked disjoint literal supports.

**Theorem 1.8 (Recover every actual complex coefficient).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_left`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Send s to the positive square root of three times i. The actual complex coefficient matrix, pulled back through the bijective typed indexing, has the uniform sparse formula as a left inverse on every complex coefficient vector. The entrywise support check supplies the matrix bridge; the arbitrary-dimension theorem supplies reconstruction.

**Theorem 1.9 (Recover every actual measurement).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_right`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same formula is a right inverse on arbitrary complex measurements of the literal six-tetrad family. These are calibrated algebraic coefficient rows. A sharp sup-norm constant, physical scalar factors, a vertex-algebra realization and the sewing-amplitude metric are separate statements and are not proved here.

**Theorem 1.10 (The actual exterior pairing).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.exterior_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.exterior_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual exterior-dual row is the exterior pairing of the coordinate covectors of the literal polarization and supported integer short vector. Its evaluation on each increasing coordinate wedge equals the complex matrix entry after the checked typed reindexing. The proof uses Mathlib exteriorPower.pairingDual_ιMulti_ιMulti and the two by two determinant formula. It does not restrict the Leech metric to a single eigenspace.

## References

- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_left`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_inverse_right`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.actual_probes`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.axis_chart`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.coefficient_actual`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.exterior_coefficients`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.forward_coefficient`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.gamma_coordinates`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.literal_bijective`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorLeech.supports`
- Dependency: [D5/S3/Arith/Lattices/Golay/LeechCubicRotation](LeechCubicRotation.md)
- Dependency: [D5/S3/Arith/Lattices/Golay/TwoAnchorInverse](TwoAnchorInverse.md)
