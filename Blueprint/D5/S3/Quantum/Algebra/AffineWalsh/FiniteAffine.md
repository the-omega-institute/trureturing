# Coordinatewise affine maps and pair arrows

## Abstract

The finite coordinatewise affine action and the partial pair arrows on a three-axis cell.

The three axes use the RationalExtension digit tables in the order 0, 1, u, 1+u, with u² = u+1. A cell code lies in Fin 64, and the first axis is the low digit. The affine and arrow carriers each have a separate equivalence to Fin 4096. The affine code places the scale above the shift. The arrow code places the target above the source. Composition places the later operation on the left. The option-valued product returns the arrow with the first source and last target when the middle endpoints match, and is empty when they differ.

**Theorem 1.1 (Arrow identities and inverses).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.identities_and_inverses`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.identities_and_inverses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every arrow f, composing on the left with the identity at its target and on the right with the identity at its source both return f. Its reverse after f returns the source identity. The product of f after its reverse returns the target identity.

**Theorem 1.2 (Evaluation of an affine product).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eval_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eval_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all affine maps f and g and every cell x, evaluating the product of g after f at x equals evaluating g at the output of f at x.

**Theorem 1.3 (Affine parameter reconstruction from two probes).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.two_probe_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.two_probe_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each affine map, the zero-cell output is its shift. Adding that output to the all-ones-cell output recovers its scale. The reconstructed pair is the original affine parameter pair. The probe codes are 0 and 21.

**Theorem 1.4 (The two probes distinguish affine maps).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eq_iff_two_probes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eq_iff_two_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two affine parameter pairs are equal exactly when their actions agree on the zero cell and on the all-ones cell.

**Theorem 1.5 (Composition of forward matrices).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any affine maps g and f, the product of their forward matrices in that order equals the forward matrix built from the scale and shift of g after f. The rows are output cells and the columns are input cells.

**Theorem 1.6 (Forward matrix of the identity).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forward matrix of the affine pair with all-ones scale and zero shift is the identity matrix.

**Theorem 1.7 (Evaluation as composition with a constant).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.comp_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.comp_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every affine map f and cell x, the product of f after the constant at x is the constant at the value of f at x.

**Theorem 1.8 (Classification of affine left zeroes).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.left_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.left_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine map is unchanged by every product with it on the left exactly when it is the constant at some cell.

**Theorem 1.9 (The least nonempty two-sided ideal).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.constant_ideal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.constant_ideal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both products of a constant with any affine map, in either order, are in the set of constants. Every nonempty subset closed under both left and right multiplication by arbitrary affine maps contains the set of constants.

**Theorem 1.10 (Exact support under composition).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.support_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.support_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all affine maps f and g, the set of nonzero multiplier axes in the product of g after f is the intersection of their supports.

**Theorem 1.11 (Rank is monotone under composition).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_comp_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_comp_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all affine maps f and g, the rank of the product of g after f is at most the smaller of their ranks.

**Theorem 1.12 (Exact size of each fiber over the image).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each affine map f and each cell y in its image, the number of cells that f sends to y is 4 raised to 3 minus the rank of f.

**Theorem 1.13 (Exact size of the affine image).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.image_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.image_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every affine map f, the number of distinct output cells is 4 raised to the number of nonzero multiplier axes.

**Theorem 1.14 (Affine maps by rank).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_stratum_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_stratum_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural number r, the number of affine parameter pairs of rank r is choose(3, r) times 3 raised to r times 64. Choose the r active axes, choose one of three nonzero digits on each active axis, and choose the shift.

**Theorem 1.15 (Strict rank drop gives a collision).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_drop_noninjective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_drop_noninjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any affine maps f and g, if the rank of g after f is strictly below the rank of f, the action of the product on cells is non-injective.

**Theorem 1.16 (Units are exactly the rank-three affine maps).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.isUnit_iff_rank_three`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.isUnit_iff_rank_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine parameter pair is a unit for composition exactly when its multiplier is nonzero on all three axes.

**Theorem 1.17 (Coordinatewise criterion for affine idempotents).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine map squares to itself exactly when, on each axis, its scale is zero or its scale is one and its shift is zero.

**Theorem 1.18 (The three-axis action has 125 idempotents).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each axis can be reset to any of its four digits or left unchanged. The three choices are independent.

**Theorem 1.19 (Affine idempotents by rank).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_by_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_by_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the axes left unchanged. Every other axis has four possible constants. The counts for ranks zero through three are 64, 48, 12 and 1.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.comp_constant`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.constant_ideal`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eq_iff_two_probes`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.eval_comp`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.fiber_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_identity`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.forwardAffine_mul`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotent_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_by_rank`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.idempotents_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.identities_and_inverses`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.image_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.isUnit_iff_rank_three`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.left_zero_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_comp_le`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_drop_noninjective`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.rank_stratum_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.support_comp`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine.two_probe_reconstruct`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension](RationalExtension.md)
