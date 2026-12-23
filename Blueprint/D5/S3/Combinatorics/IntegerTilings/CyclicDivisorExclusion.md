# Cyclic divisor exclusion

## Abstract

Cyclic divisor exclusion.

**Theorem 1.1 (Bijective prime nsmul add).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.bijective_prime_nsmul_add`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.bijective_prime_nsmul_add` (`✓ std3`). ∎

*Citation.* Ethan M. Coven, Aaron Meyerowitz (1999). *Tiling the Integers with Translates of One Finite Set*. DOI: [10.1006/jabr.1998.7628](https://doi.org/10.1006/jabr.1998.7628). URL: <https://arxiv.org/abs/math/9802122>.

*Commentary.*

If addition bijects two finite index sets with a finite abelian group, multiplying the first family's values by a prime coprime to its size preserves bijectivity. Frobenius and the all-elements sum in the group algebra prove the finite form of the dilation lemma.

**Theorem 1.2 (Differencegcd eq iff addorderof eq).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.differenceGcd_eq_iff_addOrderOf_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.differenceGcd_eq_iff_addOrderOf_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two residues modulo a positive modulus have the same gcd with the modulus exactly when their additive orders agree.

**Theorem 1.3 (Exists unit mul eq of addorderof eq).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.exists_unit_mul_eq_of_addOrderOf_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.exists_unit_mul_eq_of_addOrderOf_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Residues of equal additive order in a finite cyclic group are related by multiplication by a unit.

**Theorem 1.4 (Unit dilate).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.unit_dilate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.unit_dilate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication of the first factor by any unit preserves a cyclic factorization. Prime dilation is iterated on the canonical representative, which is coprime to the modulus. At modulus 1 this representative is zero and multiplication fixes the only residue.

**Theorem 1.5 (Factors iff card and excludes).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.factors_iff_card_and_excludes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.factors_iff_card_and_excludes` (`✓ std3`). ∎

*Citation.* A. D. Sands (1979). *On Keller's conjecture for certain cyclic groups*. DOI: [10.1017/S0013091500027747](https://doi.org/10.1017/S0013091500027747). URL: <https://doi.org/10.1017/S0013091500027747>.

*Commentary.*

Two sets factor the cyclic group precisely when their cardinalities multiply to the modulus and their distinct-pair difference gcd sets are disjoint. A collision yields a shared gcd. Conversely a shared gcd gives a collision after unit dilation.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.bijective_prime_nsmul_add`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.differenceGcd_eq_iff_addOrderOf_eq`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.exists_unit_mul_eq_of_addOrderOf_eq`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.factors_iff_card_and_excludes`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.unit_dilate`
