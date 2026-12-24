# Characterizations of the tensor reading

## Abstract

For N >= 1 cells the tensor reading is characterized among the functions of two configurations by translation invariance, the base-point condition and nonnegative Gram forms of 2 kappa - 1, and among the marginal readings by the sum of its flip values.

**Theorem 1.1 (Three equivalent characterizations of the tensor reading).**

$$1 \le N \implies ((\forall g, h, x, y,\ \kappa(g x h,g y h) = \kappa(x,y)) \land (\forall a, v,\ \kappa(1,1[a \mapsto v]) = k(1,v)) \land (\forall n, p, c,\ 0 \le \sum_{i}\sum_{j} c_{i}c_{j} (2\kappa(p_{i},p_{j}) - 1))) \iff (\operatorname{IsMarginalReading}(\kappa) \land 2^{N} \le 2 \sum_{A \subseteq \operatorname{Fin} N} \kappa(1,\operatorname{signFlip}(A))) \iff \kappa = \tau_{N}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization.tfae_tensorReading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N >= 1 and let kappa be a real function of two configurations of N unit-quaternion cells. The following are equivalent. First: kappa is invariant under cellwise two-sided translation, for all g, h, x, y; it satisfies the base-point condition kappa(1, 1[a -> v]) = k(1, v) for every cell a and every unit quaternion v, where k(u, v) = (1 + inner(u, v))/2; and every finite Gram form of 2 kappa - 1, for any number of points p_i and real coefficients c_i, is nonnegative; the Gram forms of kappa itself are not assumed. Second: kappa is a marginal reading and the mean of its 2^N flip values kappa(1, signFlip(A)) is at least 1/2. Third: kappa is the tensor reading tau_N(x, y) = (1 + prod_a inner(x_a, y_a))/2.

The tensor reading satisfies the first condition because 2 tau_N - 1 is the product of the cell overlaps, whose Gram forms are nonnegative. The first condition gives a marginal reading, since kappa is the mean of 2 kappa - 1 and the constant one, so its Gram form is half the Gram form of 2 kappa - 1 plus half the square of the sum of the coefficients. A marginal reading is the mixture of a unique fair law c, and the mean of its flip values is c(empty set). For N >= 1 this mean is at most 1/2 for every marginal reading, because the empty set is one of the sets that miss a given cell, and those carry total weight 1/2; the second condition says that the mean attains this bound. The bound is argued here and is not a separate formal statement. Nonnegativity of the Gram forms of 2 kappa - 1 at the flip configurations gives c(empty set) >= 1/2, so the first condition implies the second. When the empty set has weight 1/2, every other set that misses a cell has weight zero. With N >= 1 the only remaining set is the set of all cells, of weight 1/2, which is the law of the tensor reading.

The Gram condition cannot be dropped from the first characterization: for N = 2 the two-cell reading with parameter 2 is invariant and satisfies the base-point condition, but it is not the tensor reading. The bound N >= 1 is needed: for N = 0 every constant at least 1/2, such as 3/4, satisfies the first two conditions, while the tensor reading of zero cells is the constant 1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization.tfae_tensorReading`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification](MarginalReadingClassification.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank](TensorReadingFeatureRank.md)
