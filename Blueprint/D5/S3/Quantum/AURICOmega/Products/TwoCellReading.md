# Joint reading of two quaternion cells

## Abstract

Joint reading of two unit-quaternion cells with a weight on the product of complementary readings: expansion in the two overlaps, least value, zero set and the configurations of reading one.

**Definition 1.1 (Joint reading with weight epsilon).**

$$\kappa_{\varepsilon}(x,y) = \kappa(x_{1},y_{1})\kappa(x_{2},y_{2}) + \varepsilon(1 - \kappa(x_{1},y_{1}))(1 - \kappa(x_{2},y_{2})),\quad\kappa(q,p) = \frac{1 + \langle q, p \rangle}{2}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A configuration is a pair x = (x1, x2) of unit quaternions. The single-cell reading kappa(q, p) = (1 + inner(q, p))/2 is the quaternion comparison already present in the repository. The joint reading multiplies the two single-cell readings and adds epsilon times the product of the two complementary readings. The parameter epsilon can be any real number.

**Theorem 1.2 (Expansion in the two overlaps).**

$$\kappa_{\varepsilon}(x,y) = \frac{1 + \varepsilon}{4} + \frac{1 - \varepsilon}{4}(\langle x_{1}, y_{1} \rangle + \langle x_{2}, y_{2} \rangle) + \frac{1 + \varepsilon}{4}\langle x_{1}, y_{1} \rangle\langle x_{2}, y_{2} \rangle$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_eq_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Writing a = inner(x1, y1) and b = inner(x2, y2), the joint reading is the polynomial (1 + epsilon)/4 + (1 - epsilon)/4 (a + b) + (1 + epsilon)/4 ab for every real epsilon and every pair of configurations. The constant and the product ab carry the weight (1 + epsilon)/4, the two single overlaps carry (1 - epsilon)/4. The identity follows by expanding the definition and needs no hypothesis.

**Theorem 1.3 (Least value of the joint reading).**

$$\operatorname{IsLeast} \{\kappa_{\varepsilon}(x,y) \mid x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H})\} \min(0,\varepsilon)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_isLeast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real epsilon the set of all values of the joint reading has least element min(0, epsilon), and that value is attained. The value 0 is attained at y = (-x1, x2), where a = -1 and b = 1. The value epsilon is attained at the joint flip y = (-x1, -x2), where a = b = -1.

For the lower bound put s = 1 + a and t = 1 + b, both in the interval [0, 2]. The reading equals (st + epsilon (2 - s)(2 - t))/4, which is affine in each of s and t separately, so its least value over the square is taken at a corner. The four corners give 0, 0, epsilon and 1. No hypothesis on epsilon is needed.

**Theorem 1.4 (Zero set for a positive weight).**

$$0 < \varepsilon \implies \forall x \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \{y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}) \mid \kappa_{\varepsilon}(x,y) = 0\} = \{(x_{1},-x_{2}), (-x_{1},x_{2})\} \land (x_{1},-x_{2}) \neq (-x_{1},x_{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_zero_set_of_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive weight epsilon and every configuration x, the reading against x vanishes at exactly the two single flips (x1, -x2) and (-x1, x2), and these two configurations are different. In the corner coordinates s and t the reading is a sum of two nonnegative terms st/4 and epsilon (2 - s)(2 - t)/4; both vanish only when one of s, t is 0 and the other is 2.

The hypothesis 0 < epsilon cannot be dropped. At epsilon = 0 the reading is kappa(x1, y1) kappa(x2, y2), which vanishes at every y with y1 = -x1, an infinite set. For epsilon < 0 there are further zeros. Take y with both overlaps equal to c. The reading is (1 + epsilon)/4 + (1 - epsilon) c/2 + (1 + epsilon) c^2/4, which equals epsilon < 0 at c = -1 and 1 at c = 1, so it vanishes for some c strictly between -1 and 1. Such a y is not a single flip, because the overlaps of a single flip are -1 and 1.

**Theorem 1.5 (Reading one identifies the configuration when the weight is below one).**

$$\varepsilon < 1 \implies \forall x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ (\kappa_{\varepsilon}(x,y) = 1 \iff y = x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_eq_one_iff_of_lt_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For epsilon < 1 the joint reading equals one exactly on the diagonal y = x. In the corner coordinates the reading minus one is negative on the square except at the corner s = t = 2, which is a = b = 1, that is y1 = x1 and y2 = x2.

The hypothesis epsilon < 1 cannot be dropped: at epsilon = 1 the joint flip (-x1, -x2) also has reading one, as the next statement records.

**Theorem 1.6 (Reading one at weight one).**

$$\forall x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \kappa_{1}(x,y) = 1 \iff y = x \lor y = (-x_{1},-x_{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_one_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At epsilon = 1 the reading is (1 + ab)/2, which equals one exactly when ab = 1. Since a and b lie in [-1, 1], this happens exactly when a = b = 1 or a = b = -1, that is y = x or y is the joint flip (-x1, -x2). The joint reading at weight one therefore cannot distinguish a configuration from its joint flip.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_eq_inner`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_eq_one_iff_of_lt_one`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_isLeast`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_one_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReading.reading_zero_set_of_pos`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionComparisonModel](../QuaternionComparisonModel.md)
- Dependency: [D5/S3/Quantum/AURICOmega/TernaryComparisonProduct](../TernaryComparisonProduct.md)
