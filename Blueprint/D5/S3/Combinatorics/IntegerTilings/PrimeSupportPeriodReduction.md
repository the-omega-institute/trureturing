# Prime support reduction

## Abstract

Prime support reduction.

**Theorem 1.1 (Mulresiduehom intcast).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_intCast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_intCast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiplication map on an integer residue agrees with multiplication by p after casting into the target cyclic group.

**Theorem 1.2 (Mulresiduehom injective).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero p, multiplication by p injects residues modulo d into residues modulo p times d.

**Theorem 1.3 (Remove prime indexed).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.remove_prime_indexed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.remove_prime_indexed` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

A prime dividing the period but coprime to the first index-set size can be removed from the period by dilating and restricting the complement to the zero class modulo that prime.

**Theorem 1.4 (Injective left of bijective add).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.injective_left_of_bijective_add`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.injective_left_of_bijective_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An addition bijection forces the first indexed family to be injective. Surjectivity at zero supplies a member of the second family.

**Theorem 1.5 (Indexed iff factors image).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.indexed_iff_factors_image`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.indexed_iff_factors_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bijective indexed addition is equivalent to injective reduction of the first set and a factorization of the reduced set with the other factor.

**Theorem 1.6 (Exists prime support period).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.exists_prime_support_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.exists_prime_support_period` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

Iterating prime removal produces a positive divisor of the original period with exactly the prime divisors of the first index-set size.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.exists_prime_support_period`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.indexed_iff_factors_image`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.injective_left_of_bijective_add`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_injective`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.mulResidueHom_intCast`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction.remove_prime_indexed`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion](CyclicDivisorExclusion.md)
