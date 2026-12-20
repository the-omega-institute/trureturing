# Feature dimension of the tensor reading of quaternion cells

## Abstract

For N ≥ 1 unit-quaternion cells, the tensor reading has least feature dimension 1 + 4^N.

**Definition 1.1 (Tensor reading of N cells).**

$$\tau_{N}(x,y) = \frac{1 + \prod_{a \in \operatorname{Fin} N}\langle x_{a}, y_{a} \rangle}{2},\quad x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank.tensorReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A configuration assigns a unit quaternion to each of N cells. The tensor reading of two configurations is one half of one plus the product of the N cellwise overlaps. It is the reading (1 + inner(X, Y))/2 of the unit tensors X = x_1 tensor ... tensor x_N and Y = y_1 tensor ... tensor y_N; for N = 2 it is the two-cell joint reading at weight one.

**Theorem 1.2 (Least feature dimension of the tensor reading).**

$$1 \le N \implies \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \tau_{N}(x,y) = \langle \varphi(x), \varphi(y) \rangle\} (1 + 4^{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank.tensorReading_least_feature_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N >= 1 the least dimension of a real Euclidean space carrying a feature map of the tensor reading is 1 + 4^N. The upper bound uses one constant coordinate and the 4^N products of quaternion coordinates, one from each cell, all scaled by the inverse square root of 2.

For the lower bound take the 4^N grid configurations with every cell in {1, i, j, k}, together with the configuration whose first cell is -1 and whose other cells are 1. The tensor reading equals 1 on the diagonal and 1/2 between two distinct grid configurations; the flipped configuration reads 0 against the all-ones grid configuration and 1/2 against every other one. Any feature map sends these 1 + 4^N configurations to linearly independent vectors.

The hypothesis N >= 1 cannot be dropped. For N = 0 the empty product is 1, the tensor reading is the constant 1, and the least feature dimension is 1, not 1 + 4^0 = 2.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank.tensorReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank.tensorReading_least_feature_rank`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionComparisonModel](../QuaternionComparisonModel.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionModelMaximality](../QuaternionModelMaximality.md)
