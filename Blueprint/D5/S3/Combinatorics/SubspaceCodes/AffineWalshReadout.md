# Affine relation codes and weighted Fourier readout

## Abstract

Exact weighted Fourier readout over the affine relation code.

**Theorem 1.1 (Identify the full affine evaluation code).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.readout_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.readout_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoining a constant coordinate to the label map makes its kernel exactly the coefficient vectors of affine relations. A functional on the coefficient space is the restriction of an ambient affine functional precisely when it annihilates those relations.

**Theorem 1.2 (Cancel affine lift multiplicities in a weighted Fourier row).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.weightedWalsh_code`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.weightedWalsh_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every affine evaluation has the same number of lifts. The extra constant coordinate multiplies a row by one common sign, which disappears under absolute value. Thus the weighted row magnitude can be read on the affine evaluation code, for arbitrary weights and a multiplicative character of unit magnitude.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.readout_iff`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.weightedWalsh_code`
