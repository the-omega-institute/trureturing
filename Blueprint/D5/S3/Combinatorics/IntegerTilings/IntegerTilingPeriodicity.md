# Periodicity of finite integer tilings

## Abstract

Periodicity of finite integer tilings.

**Theorem 1.1 (Periodic complement).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.periodic_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.periodic_complement` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

Every complement in a tiling by a finite integer tile is periodic. Its pattern on an interval of the tile's diameter determines each adjacent value by uniqueness.

**Theorem 1.2 (Factorization of periodic complement).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.factorization_of_periodic_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.factorization_of_periodic_complement` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

A positive period of the complement of an integer tiling gives a bijective cyclic addition map after reduction modulo that period.

**Theorem 1.3 (Tiles of cyclic factorization).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_of_cyclic_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_of_cyclic_factorization` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

A bijective addition map into ZMod N gives an integer tiling by pulling its complement back to the integers. The implication also covers N = 0, where ZMod 0 is the integers.

**Theorem 1.4 (Tiles iff cyclic factorization).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_iff_cyclic_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_iff_cyclic_factorization` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

An integer set tiles exactly when it has a bijective cyclic addition map at some positive period.

**Theorem 1.5 (Exists prime support factorization).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.exists_prime_support_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.exists_prime_support_factorization` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

A finite integer tile has injective reduction at a positive cyclic factorization period supported exactly on the primes of its cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.exists_prime_support_factorization`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.factorization_of_periodic_complement`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.periodic_complement`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_iff_cyclic_factorization`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity.tiles_of_cyclic_factorization`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile](PowerOfTwoTile.md)
- Dependency: [D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction](PrimeSupportPeriodReduction.md)
