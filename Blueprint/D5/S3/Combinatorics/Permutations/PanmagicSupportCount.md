# Counting the affine panmagic frequency support

## Abstract

Count the frequency pairs produced by affine panmagic slopes in residue rings.

**Theorem 1.1 (The number of frequency pairs factors over prime powers).**

Lean statement: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

For every positive order n divisible by neither 2 nor 3, the number of supported pairs is the product over the prime powers exactly dividing n of one plus (p minus one) times (p minus three) times the sum of p to the power 2j over 0 ≤ j < e, where e is the exponent of p. Use coordinates (r,s) in which r equals minus the allowed slope times s. An allowed slope and both its neighbors are units. In modulus p to the power e, the pairs with s a unit are in bijection with the choices of that unit and of the slope. Pairs with s a nonunit arise by multiplication by p from the support at the previous power. The count starts with one pair at modulus one. For coprime moduli each local frequency pair and its local slope witness combine by the Chinese remainder theorem.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization`
