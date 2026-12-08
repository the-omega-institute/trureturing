# Chung's central coprime binomial band

## Abstract

Largest prime powers and membership in Chung's central coprime binomial band.

**Definition 1.1 (Largest prime power).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall e \in \mathbb{N},\; (\operatorname{MaxPrimePower}\left(n, P, p, e\right)) \iff ((\operatorname{Nat.Prime}\left(p\right)) \land (0 < e) \land (P = p^{e}) \land (P \le n) \land (\forall q \in \mathbb{N},\; \forall f \in \mathbb{N},\; (\operatorname{Nat.Prime}\left(q\right)) \implies ((0 < f) \implies ((q^{f} \le n) \implies (q^{f} \le P)))))$$

*Formalization.* `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.MaxPrimePower` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

The paper writes P = p^e for the largest prime power at most n, with p prime and e positive. The lower edge of the central band is n-P.

**Definition 1.2 (Central coprime binomial coefficients).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \operatorname{B1}\left(n, P\right) = \{\operatorname{Nat.choose}\left(n, k\right) \mid k \in \operatorname{Finset.range}\left(n + 1\right), (n - P < k) \land (k < P) \land (\operatorname{Nat.Coprime}\left(n, k\right))\}$$

*Formalization.* `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.B1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

The finite set is the image of the admissible lower indices under the binomial coefficient. Both band inequalities are strict, and coprimality is with the row index.

**Theorem 1.3 (Membership in the central band).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \forall a \in \mathbb{N},\; (P \le n) \implies ((a \in \operatorname{B1}\left(n, P\right)) \iff (\exists k \in \mathbb{N},\; (n - P < k) \land (k < P) \land (\operatorname{Nat.Coprime}\left(n, k\right)) \land (\operatorname{Nat.choose}\left(n, k\right) = a)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.mem_B1_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

When P is at most n, a member of the finite image has exactly the indicated index description. The inequalities already imply the index lies in the natural range.

**Theorem 1.4 (Existence of a maximal prime power).**

$$\forall n \in \mathbb{N},\; (2 \le n) \implies (\exists P \in \mathbb{N},\; \exists p \in \mathbb{N},\; \exists e \in \mathbb{N},\; \operatorname{MaxPrimePower}\left(n, P, p, e\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.max_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

The finite set of prime powers at most n contains two. Its maximum supplies P and a prime base with positive exponent.

## References

- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.B1`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.MaxPrimePower`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.max_exists`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand.mem_B1_iff`
