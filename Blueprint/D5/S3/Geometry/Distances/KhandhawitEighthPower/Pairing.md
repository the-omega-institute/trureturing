# Pair identity and rigidity

## Abstract

A finite set of indices represents off-center points with multiplicity. The pairing relies on symmetric cosines, diagonal value one, positive radii and weighted zonal equations.

The source problem is Khandhawit Conjecture 4.3 at p = 4.

**Theorem 1.1 (WeightedZonalMoments unweight).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.unweight_zonal_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.unweight_zonal_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal positive radii allow cancellation of the four positive radial weights.

**Theorem 1.2 (sum rowKernel).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.sum_rowKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.sum_rowKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weighted zonal equations reduce the sum of the row kernel to the number of indices.

**Theorem 1.3 (rowKernel diagonal).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.rowKernel_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.rowKernel_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal row value is the angular kernel at one.

**Theorem 1.4 (pair identity).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.pair_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.pair_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the weighted row identities and grouping off-diagonal terms into unordered pairs gives the exact diagonal-deficit identity.

**Theorem 1.5 (cardinality bound).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.cardinality_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.cardinality_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonnegative pair sum forces the number of off-center indices to be at least d(d+3)/2.

**Theorem 1.6 (W4 eq zero iff).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.W4_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.W4_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A pair with a valid cosine contributes zero precisely when its radii agree and its angular kernel vanishes.

**Theorem 1.7 (equality rigidity).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.equality_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.equality_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality forces common positive radius, angular zeros and u i j distinct from one for distinct indices i and j in the index set, and unweighted row equations.

**Theorem 1.8 (euclidean cardinality rigidity).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.euclidean_cardinality_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.euclidean_cardinality_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d at least two, a nonempty finite index set, positive radii, Euclidean unit directions and the weighted zonal equations at every unit test direction, the bound holds, and equality supplies common radius, injectivity on the index set and the unweighted equations at every unit test direction.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.W4_eq_zero_iff`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.cardinality_bound`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.equality_rigidity`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.euclidean_cardinality_rigidity`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.pair_identity`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.rowKernel_diagonal`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.sum_rowKernel`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.unweight_zonal_moments`
- Dependency: [D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel](ScalarKernel.md)
