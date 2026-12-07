# Ward conservation under affine time shear

## Abstract

The compact stress symbol has a Ward correction under affine source time shear.

**Theorem 1.1 (Conserved stress reassembly and the sampled-stress obstruction).**

Lean statement: `D5/S3/Geometry/Lorentz/AffineWardShear.affine_ward`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/AffineWardShear.affine_ward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine time shear changes the spatial derivative at fixed laboratory time by subtracting the corresponding shear slope times the time derivative. Reassemble the symmetric stress from those changed spatial derivatives. The spatial divergence and trace both vanish as identities of the commuting derivative symbols.

For the old stress symbol contracted with the changed derivatives, the universal zero-divergence law holds exactly at zero shear. The test symbols on the first and second spatial axes detect all three slope components.

The continuum replay compares these two prescriptions at finite distance for a longitudinal affine shear. It includes the chain-rule coefficients, a nonzero sampled-stress residual, and source support in the causal future after a constant delay.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1800

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/AffineWardShear.affine_ward`
