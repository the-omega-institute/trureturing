# Flipped configurations and the zeros of the tensor reading

## Abstract

The value of a mixture of cell overlaps at a configuration and a flip of it, and the pairs of configurations at which the tensor reading of N cells is zero.

**Theorem 1.1 (Value of a mixture at a flipped configuration).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \forall x:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \forall A \subseteq \operatorname{Fin} N,\ \operatorname{mixture}_{c}(x,x \cdot \operatorname{signFlip}(A)) = \sum_{S \subseteq \operatorname{Fin} N} c(S) (-1)^{\lvert \{a \in S \mid a \in A\} \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros.mixture_mul_signFlip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A configuration assigns a unit quaternion to each of N cells. For real weights c on the sets of cells, mixture_c(x, y) is the sum over all sets S of c(S) times the product over the cells a of S of inner(x_a, y_a). The configuration signFlip(A) is -1 on the cells of A and 1 on the other cells, so x signFlip(A) is x with the sign changed in the cells of A.

The value at x and x signFlip(A) is the sum of the weights with the signs (-1)^|S cap A|. It does not depend on x, and no condition on the weights is needed. This is a direct consequence of two known facts: the mixture does not change when both configurations are multiplied on the left by the same configuration, so x can be replaced by the configuration of ones, and there the value is known.

**Theorem 1.2 (Zeros of the tensor reading).**

$$\forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \tau_{N}(x,y) = 0 \iff \exists A \subseteq \operatorname{Fin} N,\ \operatorname{Odd}(\lvert A \rvert) \land y = x \cdot \operatorname{signFlip}(A)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros.tensorReading_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor reading tau_N(x, y) is (1 + P)/2, where P is the product over all cells a of inner(x_a, y_a). It is zero exactly when y is obtained from x by changing the sign in an odd number of cells.

The product P is the mixture whose only nonzero weight is one, on the set of all cells. By the theorem above its value at x and x signFlip(A) is (-1)^|A|, so the reading of this pair is zero exactly when |A| is odd. Conversely, let the reading of x and y be zero. Then P = -1, so there is at least one cell, since the empty product is one. Change the sign of y in one cell. The product becomes one, and the known description of the pairs at which a mixture with nonnegative weights of total one has the value one shows that the changed y is x or -x in every cell. Hence y_a is x_a or -x_a for every cell a, and y = x signFlip(A) for the set A of cells in which y and x differ. By the first step |A| is odd.

The statement holds for every N. For N = 0 both sides are false: the reading is one, and the only set of cells is empty. For N >= 1 the set A is determined by x and y, because a unit quaternion differs from its negative; so every configuration x has exactly 2^(N-1) configurations y of reading zero. For N = 1 this is -x, and for N = 2 these are (-x_1, x_2) and (x_1, -x_2). These cases and the count are checked by hand and are not part of the formal statement.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros.mixture_mul_signFlip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros.tensorReading_eq_zero_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalComparison](MarginalComparison.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank](TensorReadingFeatureRank.md)
