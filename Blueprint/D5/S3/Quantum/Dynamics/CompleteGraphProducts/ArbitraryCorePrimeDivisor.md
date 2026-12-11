# Prime-divisible extensions of a finite core

## Abstract

Reciprocal coprimality gives a return floor after a prime-divisible extension.

A shifted order is the order of a complete graph minus one. Let E be the finite core and B the list of additional shifted orders. Write P(E) for the monic shifted integral return numerator and Rev(P(E)) for its coefficient reversal. Red(p,Q) reduces the coefficients of Q in the field with p elements. Append concatenates lists, and Perm allows all permutations, including repeated shifted orders. G(a,L) is the direct product represented by the list L with the singleton [a] appended, with vertex type V(a,L). The function A gives the diagonal adjacency return amplitude.

**Theorem 1.1 (A common positive return floor from coprimality of the core).**

$$\forall p \in \mathbb{N}, \forall E,B \in \operatorname{List}\left(\mathbb{N}\right), (\operatorname{Prime}\left(p\right) \land (\forall b \in E, 2 \le b) \land (\forall b \in B, 2 \le b) \land (\forall b \in B, p \mid b) \land \operatorname{IsCoprime}\left(\operatorname{Red}\left(p, \operatorname{P}\left(E\right)\right), \operatorname{Red}\left(p, \operatorname{Rev}\left(\operatorname{P}\left(E\right)\right)\right)\right)) \Rightarrow \exists C \in \mathbb{R}, 0 < C \land (\forall a \in \mathbb{N}, \forall L \in \operatorname{List}\left(\mathbb{N}\right), \operatorname{Perm}\left(\operatorname{Append}\left(L, [a]\right), \operatorname{Append}\left(E, B\right)\right) \Rightarrow \forall u \in \operatorname{V}\left(a, L\right), \forall t \in \mathbb{R}, C \le \left\lVert \operatorname{A}\left(\operatorname{G}\left(a, L\right), u, t\right) \right\rVert)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor.productGraph_floor_of_coprime_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

When E and B are both empty, no list ending in [a] permutes their concatenation. Any positive bound then satisfies the same implication.

At a shifted order b divisible by p, the numerator recurrence reduces to substitution of X^b for X. Monicity and the degree bound for the other term give the same substitution for the reciprocal. Applying each substitution to a Bézout identity transports coprimality from the core to the entire list with B in front.

Reciprocal coprimality excludes zeros of the integral numerator on the unit circle. Evaluation at exp(it) shows that the normalized return spectrum is nonzero at each real time. Its continuous modulus has a positive minimum over one period. The spectral identity at every vertex and permutation invariance of the spectrum give the same minimum for every factor ordering.

**Theorem 1.2 (Two triangle factors and a prime-divisible extension).**

$$\forall p \in \mathbb{N}, \forall B \in \operatorname{List}\left(\mathbb{N}\right), (\operatorname{Prime}\left(p\right) \land (\forall b \in B, 2 \le b) \land (\forall b \in B, p \mid b) \land p \neq 3) \Rightarrow \exists C \in \mathbb{R}, 0 < C \land (\forall a \in \mathbb{N}, \forall L \in \operatorname{List}\left(\mathbb{N}\right), \operatorname{Perm}\left(\operatorname{Append}\left(L, [a]\right), \operatorname{Append}\left([2,2], B\right)\right) \Rightarrow \forall u \in \operatorname{V}\left(a, L\right), \forall t \in \mathbb{R}, C \le \left\lVert \operatorname{A}\left(\operatorname{G}\left(a, L\right), u, t\right) \right\rVert)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor.two_triangles_prime_extension_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

Two triangles have shifted orders [2,2]. The numerator is X²(X³ + 2)² and its reciprocal is (1 + 2X³)². The reciprocal factor 1 + 2X³ is coprime to X by its constant term. Subtracting twice X³ + 2 from 1 + 2X³ leaves −3, which is invertible for every prime other than three. Coprimality survives the powers and product, so the arbitrary-core theorem applies to every extension in the statement, including in characteristic two.

In characteristic three, X = 1 is a common root of the two reduced polynomials. This prime therefore lies outside the coprimality criterion. For p = 5, the shifted orders [2,2,5,5,5] satisfy the two-triangle criterion. Each prime divides at most three of these five shifted orders.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor.productGraph_floor_of_coprime_core`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor.two_triangles_prime_extension_floor`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor](PartialPrimeDivisor.md)
