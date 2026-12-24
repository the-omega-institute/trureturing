# Feature dimension of the two-cell joint reading

## Abstract

Positive semidefiniteness of the two-cell joint reading and its least feature dimension for every admissible weight.

**Theorem 1.1 (A twenty-five dimensional feature map).**

$$-1 \le \varepsilon \land \varepsilon \le 1 \implies \exists \varphi:\operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}) \to \mathbb{R}^{25},\ \forall x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \kappa_{\varepsilon}(x,y) = \langle \varphi(x), \varphi(y) \rangle$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.exists_feature_twentyFive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For -1 <= epsilon <= 1 the joint reading is the Gram kernel of a map into 25-dimensional real Euclidean space. By the overlap expansion the reading is (1 + epsilon)/4 times the constant 1 plus the product overlap inner(x1 tensor x2, y1 tensor y2), plus (1 - epsilon)/4 times the sum of the two single overlaps. The feature vector collects 1 coordinate for the constant, 4 coordinates for each of x1 and x2, and 16 coordinates for the tensor x1 tensor x2, each block scaled by the square root of its weight.

Both weights are nonnegative exactly when -1 <= epsilon <= 1. Outside this range no feature map of any dimension exists, by the Gram criterion below.

**Theorem 1.2 (Gram criterion).**

$$(\forall n \in \mathbb{N},\ \forall x:\operatorname{Fin} n \to \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \forall c:\operatorname{Fin} n \to \mathbb{R},\ 0 \le \sum_{i}\sum_{j} c_{i}c_{j}\kappa_{\varepsilon}(x_{i},x_{j})) \iff -1 \le \varepsilon \land \varepsilon \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.gram_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite Gram form of the joint reading is nonnegative exactly when -1 <= epsilon <= 1. If the weight lies in that range, the twenty-five dimensional feature map writes the Gram form as the squared norm of the sum of c_i times the feature of x_i.

Conversely take the four sign configurations (1, 1), (1, -1), (-1, 1) and (-1, -1). With all coefficients equal to 1 the Gram form equals 4 (1 + epsilon), so epsilon >= -1. With coefficients 1, 1, -1, -1, which follow the sign of the first cell, the Gram form equals 4 (1 - epsilon), so epsilon <= 1.

**Theorem 1.3 (Least feature dimension of the two-cell joint reading).**

$$-1 \le \varepsilon \land \varepsilon \le 1 \implies \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \varphi:\operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}) \to \mathbb{R}^{r},\ \forall x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \kappa_{\varepsilon}(x,y) = \langle \varphi(x), \varphi(y) \rangle\} d(\varepsilon),\quad d(\varepsilon) = \begin{cases}8 & \varepsilon = -1,\\17 & \varepsilon = 1,\\25 & -1 < \varepsilon < 1\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.least_feature_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the whole range -1 <= epsilon <= 1 the least dimension of a real Euclidean space carrying a feature map of the joint reading is 8 at epsilon = -1, 17 at epsilon = 1 and 25 strictly in between. The twenty-five dimensional map above is the upper bound for every weight; at the two endpoints one of the two weights (1 + epsilon)/4 and (1 - epsilon)/4 vanishes and the corresponding blocks drop out.

Interior weights. Write a quaternion q through the five coordinates (1, re q, imI q, imJ q, imK q). The reading is a sum over pairs (k, l) of these coordinates of the product of the k-th coordinates of x1 and y1 and the l-th coordinates of x2 and y2, with weight (1 + epsilon)/4 when k and l are both constant or both quaternionic and (1 - epsilon)/4 otherwise. All 25 weights are positive exactly when |epsilon| < 1. Sample each cell at -1, 1, i, j and k; the five by five coordinate matrix of these quaternions is invertible, so any feature map sends the twenty-five grid configurations to linearly independent vectors.

Weight minus one. The reading is (inner(x1, y1) + inner(x2, y2))/2, with the feature vector (x1, x2) divided by the square root of 2. The six configurations (e, 1) and (1, e) with e in {i, j, k}, together with (1, 1) and (-1, 1), have an invertible Gram matrix, so eight dimensions are needed.

Weight one. The reading is (1 + inner(x1 tensor x2, y1 tensor y2))/2, which is the tensor reading of two cells. The value 17 = 1 + 4^2 is the case N = 2 of the least feature dimension of the tensor reading and is transferred from that theorem rather than proved again.

The hypothesis -1 <= epsilon <= 1 cannot be dropped: outside this range the Gram criterion produces a negative Gram form, so no feature map of any dimension exists and the set has no least element.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.exists_feature_twentyFive`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.gram_nonneg_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.least_feature_rank`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank](TensorReadingFeatureRank.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TwoCellReading](TwoCellReading.md)
