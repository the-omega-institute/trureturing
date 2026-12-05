# Zero-sum subsets of a power-of-two construction

## Abstract

Exact minimum zero-sum size in the power-of-two counterexample family.

**Definition 1.1 (Decomposable finite sets).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.Decomposable`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.Decomposable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

A decomposable finite set is nonempty and contains two summands for each element. The summands can coincide.

**Definition 1.2 (Least zero-sum size).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.z`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.z` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Take the minimum of the cardinalities of the nonempty zero-sum subsets and the fallback cardinality of the ambient set plus one.

**Definition 1.3 (Integer inclusion).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.intToReal`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.intToReal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

The integer-to-real inclusion is injective and preserves addition.

**Definition 1.4 (The integer construction).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.A`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.A` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

For h equal to two to the power k, take the powers of two through h, the three negatives −4h, −3h and −2h, and the three positives 4h + 1, 5h + 1 and 6h + 1.

**Definition 1.5 (The real construction).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.AReal`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.AReal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Take the image of the integer construction under the integer inclusion.

**Theorem 1.6 (Exact minimum for the power-of-two family).**

$$\forall (k:\mathbb{N}), (\operatorname{Decomposable}\left(\operatorname{A}\left(k\right)\right)\land \left\lVert \operatorname{A}\left(k\right) \right\rVert=k+7\land \operatorname{z}\left(\operatorname{A}\left(k\right)\right)=k+3)\land (\operatorname{Decomposable}\left(\operatorname{AReal}\left(k\right)\right)\land \left\lVert \operatorname{AReal}\left(k\right) \right\rVert=k+7\land \operatorname{z}\left(\operatorname{AReal}\left(k\right)\right)=k+3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.construction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

For every natural k, the decomposition identities stay inside the set. At k = 0, the exceptional power 1 decomposes as 5 + (−4). The powers of two below h sum to h − 1. Every nonempty zero-sum subset must use exactly one of the three largest positives. Its offset one forces the sum of the selected lower powers to be h − 1 modulo h, so all k lower powers occur. The largest positive chosen requires at least two negatives. Taking 4h + 1 with −3h, −2h and the lower powers attains the bound. Integer casting preserves decomposition, cardinality and zero-sum subsets.

## References

- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.A`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.AReal`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.Decomposable`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.construction`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.intToReal`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction.z`
