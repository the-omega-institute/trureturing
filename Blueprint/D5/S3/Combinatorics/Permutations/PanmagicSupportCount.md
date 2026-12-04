# Counting the affine panmagic frequency support

## Abstract

Count the frequency pairs produced by affine panmagic slopes in residue rings.

**Definition 1.1 (Allowed slopes).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] \forall a \in R,\; \operatorname{Allowed}\left(a\right) \iff \operatorname{IsUnit}\left(a\right) \land \operatorname{IsUnit}\left(a-1\right) \land \operatorname{IsUnit}\left(a+1\right)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.Allowed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The slope and both of its neighbors are units.

**Definition 1.2 (Supported frequency pairs).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] \forall r \in R,\; \forall s \in R,\; (r,s) \in \operatorname{Support}\left(R\right) \iff \exists a \in R,\; \operatorname{Allowed}\left(a\right) \land r = -(as)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.Support` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The coordinates are ordered with the column frequency first. The witness is an allowed slope in the same ring.

**Definition 1.3 (The factor at a prime power).**

$$\forall p \in \mathbb{N},\; \forall e \in \mathbb{N},\; \operatorname{localFactor}\left(p, e\right) = 1 + (p-1)(p-3)\sum_{0 \le j < e} p^{2j}$$

*Formalization.* `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.localFactor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The expression uses natural-number subtraction. In the factorization theorem p is prime and at least five.

**Theorem 1.4 (The number of frequency pairs factors over prime powers).**

$$\forall n \in \mathbb{N},\; (n \neq 0 \land \neg (2 \mid n) \land \neg (3 \mid n)) \implies \operatorname{card}\left(\operatorname{Support}\left(\operatorname{ZMod}\left(n\right)\right)\right) = \prod_{p \in \operatorname{primeFactors}\left(n\right)} \operatorname{localFactor}\left(p, \operatorname{factorization}\left(n, p\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

In a prime-power modulus the pairs with unit second coordinate are in bijection with the choices of that unit and of the slope. Pairs with nonunit second coordinate arise by multiplication by the prime from the support at the previous power. The count starts with one pair at modulus one. For coprime moduli the Chinese remainder theorem combines both the local frequency pairs and their local slope witnesses.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.Allowed`
- Truth anchor: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.Support`
- Truth anchor: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.localFactor`
- Truth anchor: `D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization`
