# Actual proportional reciprocal diagonal obstruction

## Abstract

Exact proportional reciprocal pair obstruction in the rank-one commuting diagonal chart

**Definition 1.1 (Literal alpha-coordinate affine determinant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.lineDet`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.lineDet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The determinant of two difference vectors for three real scalar and transverse coordinates is zero precisely on their collinear chart. This is the original determinant used in both proportional obstruction endpoints and the later constant-slope unit ellipse.

**Theorem 1.2 (Affine coordinate reconstruction from a nonzero coordinate difference).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.affine_line`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.affine_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the first two coordinates differ and the literal three-point determinant vanishes, the other coordinate is one affine function across all three rows. The original helper is reused by the constant squared slope profile obstruction, with the coordinate roles exchanged.

**Theorem 1.3 (Nonunit proportional reciprocal ratio forces zero axial entries).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_nonunit_ratio_axial_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_nonunit_ratio_axial_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three literal normalized scalar and imaginary-coordinate collinearity equations of the proportional reciprocal chart are incompatible with nonzero axial data when the proportionality ratio squared is not one. Exact reciprocal Vandermonde factors and the shared coefficient determinant force every axial entry to vanish. This yields the previously excluded common perpendicular complex-field case in the independent branch; full quaternionic chart attachment remains written.

**Theorem 1.4 (Unit proportional reciprocal ratio forces a repeated actual profile).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_unit_ratio_repeated_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_unit_ratio_repeated_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For proportional ratio plus or minus one, actual normalized collinearity, real cyclic correlation, reciprocal zero sums and unit-coordinate identities force orthogonal zero-sum reciprocal vectors. Their exact two-dimensional projector identity forces the three reciprocal beta squares to solve one nonzero quadratic, hence two squares coincide. The established equal-profile dependency criterion and full frame reduction remain written mathematics. This excludes proportional pairs in the independent rowwise commuting rank-one chart, not arbitrary noncommuting Kramers or MUB6 quartets.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_nonunit_ratio_axial_zero`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.actual_proportional_unit_ratio_repeated_profile`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.affine_line`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal.lineDet`
