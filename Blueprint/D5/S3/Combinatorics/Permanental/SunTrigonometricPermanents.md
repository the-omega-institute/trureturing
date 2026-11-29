# Sun’s sine and tangent permanent congruences

## Abstract

Sun’s odd composite sine and tangent permanent congruences.

**Definition 1.1 (s).**

$$\forall n \in \mathbb{N},\; s\left(n\right) = \frac{2^{\frac{n - 1}{2}}}{\operatorname{Real.sqrt}\left((n: \mathbb{R})\right)} \cdot \operatorname{Matrix.permanent}\left(\operatorname{Matrix.of}\left((\lambda j k: Fin\left(\frac{n - 1}{2}\right) \mapsto \operatorname{Real.sin}\left(\frac{2 \cdot \operatorname{Real.pi} \cdot ((\operatorname{Fin.val}\left(j\right): \mathbb{R}) + 1) \cdot ((\operatorname{Fin.val}\left(k\right): \mathbb{R}) + 1)}{(n: \mathbb{R})}\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.s` (`✓ std3`).

*Citation.* Zhi-Wei Sun (2022). *Arithmetic properties of some permanents*. DOI: [10.48550/arXiv.2108.07723](https://doi.org/10.48550/arXiv.2108.07723). URL: <https://arxiv.org/abs/2108.07723v7>.

*Commentary.*

Equation (1.19) defines the sine permanent with the factor 2^((n−1)/2) divided by the positive square root of n.

**Definition 1.2 (t).**

$$\forall n \in \mathbb{N},\; t\left(n\right) = \frac{1}{\operatorname{Real.sqrt}\left((n: \mathbb{R})\right)} \cdot \operatorname{Matrix.permanent}\left(\operatorname{Matrix.of}\left((\lambda j k: Fin\left(\frac{n - 1}{2}\right) \mapsto \operatorname{Real.tan}\left(\frac{\operatorname{Real.pi} \cdot ((\operatorname{Fin.val}\left(j\right): \mathbb{R}) + 1) \cdot ((\operatorname{Fin.val}\left(k\right): \mathbb{R}) + 1)}{(n: \mathbb{R})}\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.t` (`✓ std3`).

*Citation.* Zhi-Wei Sun (2022). *Arithmetic properties of some permanents*. DOI: [10.48550/arXiv.2108.07723](https://doi.org/10.48550/arXiv.2108.07723). URL: <https://arxiv.org/abs/2108.07723v7>.

*Commentary.*

Equation (1.22) defines the tangent permanent with the factor one divided by the positive square root of n.

**Definition 1.3 (claim).**

$$claim = (\forall n \in \mathbb{N},\; 1 < n \Rightarrow \left(Odd\left(n\right) \Rightarrow \left(\left(\neg \operatorname{Nat.Prime}\left(n\right)\right) \Rightarrow \left((\exists S \in \mathbb{Z},\; s\left(n\right) = (S: \mathbb{R}) \land (n: \mathbb{Z}) \mid (S)) \land (\exists T \in \mathbb{Z},\; t\left(n\right) = (T: \mathbb{R}) \land (n: \mathbb{Z}) \mid (T))\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.claim` (`✓ std3`).

*Citation.* Zhi-Wei Sun (2022). *Arithmetic properties of some permanents*. DOI: [10.48550/arXiv.2108.07723](https://doi.org/10.48550/arXiv.2108.07723). URL: <https://arxiv.org/abs/2108.07723v7>.

*Commentary.*

Conjecture 4.6(i), p. 27: “If n > 1 is odd and composite, then sₙ ≡ 0 (mod n).” Conjecture 4.7(i), p. 27: “For any odd composite number n > 1, we have tₙ ≡ 0 (mod n).” The existential integers identify the real expressions with the integer quantities in these congruences.

**Theorem 1.4 (factorialSquare).**

$$\forall n \in \mathbb{N},\; 1 < n \Rightarrow \left(Odd\left(n\right) \Rightarrow \left(\exists S \in \mathbb{Z},\; \exists T \in \mathbb{Z},\; s\left(n\right) = (S: \mathbb{R}) \land \left(t\left(n\right) = (T: \mathbb{R}) \land \left((n: \mathbb{Z}) \mid (S - (\operatorname{Nat.factorial}\left(\frac{n - 1}{2}\right): \mathbb{Z})^{2}) \land (n: \mathbb{Z}) \mid (T - (\operatorname{Nat.factorial}\left(\frac{n - 1}{2}\right): \mathbb{Z})^{2})\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare` (`✓ std3`). ∎

*Resolves.* `Problems/sun-2108-conjecture-4-7-i` (proved) by `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-2108-conjecture-4-7-i","declaration_gid":"D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhi-Wei Sun (2022). *Arithmetic properties of some permanents*. DOI: [10.48550/arXiv.2108.07723](https://doi.org/10.48550/arXiv.2108.07723). URL: <https://arxiv.org/abs/2108.07723v7>.

*Commentary.*

The signed-cycle expansion cancels noninjective row assignments in pairs. Character orthogonality computes the integral cycle sums and compares them with the constant rows of column augmentations. The first-column products give exactly the two normalization factors. The augmentations are the positive column indices, which gives the square of the factorial of their number. For odd composite n, the factorial square is divisible by n as shown in result. The congruence for T then gives Conjecture 4.7(i).

**Theorem 1.5 (result).**

$$\forall n \in \mathbb{N},\; 1 < n \Rightarrow \left(Odd\left(n\right) \Rightarrow \left(\left(\neg \operatorname{Nat.Prime}\left(n\right)\right) \Rightarrow \left((\exists S \in \mathbb{Z},\; s\left(n\right) = (S: \mathbb{R}) \land (n: \mathbb{Z}) \mid (S)) \land (\exists T \in \mathbb{Z},\; t\left(n\right) = (T: \mathbb{R}) \land (n: \mathbb{Z}) \mid (T))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.result` (`✓ std3`). ∎

*Resolves.* `Problems/sun-2108-conjecture-4-6-i` (proved) by `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-2108-conjecture-4-6-i","declaration_gid":"D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhi-Wei Sun (2022). *Arithmetic properties of some permanents*. DOI: [10.48550/arXiv.2108.07723](https://doi.org/10.48550/arXiv.2108.07723). URL: <https://arxiv.org/abs/2108.07723v7>.

*Commentary.*

Every odd composite order is a product of two factors at least three. Both factors are at most the number of columns, so their product divides the square of its factorial. Inversion of the permutation identifies the column-indexed permanent with the source’s row-indexed permanent. The first conjunct gives Conjecture 4.6(i) and the second gives Conjecture 4.7(i).

## References

- Truth anchor: `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.claim`
- Truth anchor: `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare`
- Truth anchor: `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.result`
- Truth anchor: `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.s`
- Truth anchor: `D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.t`
