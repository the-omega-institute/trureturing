# Descent of factorizations to integer exponents

## Abstract

Each symmetric odd-augmentation factor of an integer-supported product comes from an integer-exponent sum.

**Theorem 1.1 (Descent of factorizations to integer exponents).**

$$\begin{aligned}\forall p: \operatorname{AddMonoidAlgebra}(\mathbb{N}, \mathbb{R}), \forall q: \operatorname{AddMonoidAlgebra}(\mathbb{N}, \mathbb{R}), \forall b: \operatorname{AddMonoidAlgebra}(\mathbb{N}, \mathbb{Z}), \operatorname{Symmetric}(p) \Rightarrow \operatorname{Symmetric}(q) \Rightarrow\\\operatorname{Odd}(\operatorname{augmentation}(p)) \Rightarrow \operatorname{Odd}(\operatorname{augmentation}(q)) \Rightarrow p \cdot q = \operatorname{integerToReal}(b) \Rightarrow\\\exists u: \operatorname{AddMonoidAlgebra}(\mathbb{N}, \mathbb{Z}), \exists v: \operatorname{AddMonoidAlgebra}(\mathbb{N}, \mathbb{Z}), \operatorname{integerToReal}(u) = p \land \operatorname{integerToReal}(v) = q \land u \cdot v = b\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Support.factorization_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Augmentation is the sum of the coefficients. Symmetry and odd augmentation force strictly positive central coefficients. Those coefficients preserve the support of each factor in their product. The map integerToReal embeds the integer exponent lattice.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Support.factorization_descends`
