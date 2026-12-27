# Gram energies and six coordinates for the signed fidelity

## Abstract

The signed fidelity of rational unit quaternions is half a dot product of five rational coordinates, so its Gram energies are half a sum of five squares and nonnegative, and it is a dot product of six rational coordinates that two-sided multiplication preserves.

A spinor p is an integer quaternion num(p) with a positive integer radius r(p) whose square is the squared norm of num(p). It represents the rational unit quaternion num(p)/r(p) and need not be in lowest terms. The signed fidelity of two spinors is kappa(p, q) = (r(p)r(q) + num(p)·num(q)) / (2r(p)r(q)), where the dot is the Euclidean dot product of the four integer coordinates. It equals 1 at q = p and 0 at the antipode of p. Rational values are compared by cross multiplication.

Write w(p), x(p), y(p) and z(p), or w, x, y and z, for the four coordinates of the unit quaternion of p, which are the coordinates of num(p) divided by r(p). The vector feature(p) has the six rational entries 1/2, 1/2, (w + x)/2, (w - x)/2, (y + z)/2 and (y - z)/2, and dot is the ordinary dot product of six rational numbers. The number six is what this construction uses. It is not claimed to be the smallest possible dimension.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Gram energies are half a sum of five squares).**

$$\left(\forall p \in Spinors, q \in Spinors,\; \frac{1 + \operatorname{w}\left(p\right) \cdot \operatorname{w}\left(q\right) + \operatorname{x}\left(p\right) \cdot \operatorname{x}\left(q\right) + \operatorname{y}\left(p\right) \cdot \operatorname{y}\left(q\right) + \operatorname{z}\left(p\right) \cdot \operatorname{z}\left(q\right)}{2} = \operatorname{kappa}\left(p, q\right)\right) \land \left(\forall p \in SpinorSequences,\; \forall c \in RationalSequences,\; \forall n \in \mathbb{N},\; \sum_{i < n} \sum_{j < n} c_{i} \cdot c_{j} \cdot \frac{1 + \operatorname{w}\left(p_{i}\right) \cdot \operatorname{w}\left(p_{j}\right) + \operatorname{x}\left(p_{i}\right) \cdot \operatorname{x}\left(p_{j}\right) + \operatorname{y}\left(p_{i}\right) \cdot \operatorname{y}\left(p_{j}\right) + \operatorname{z}\left(p_{i}\right) \cdot \operatorname{z}\left(p_{j}\right)}{2} = \frac{{(\sum_{i < n} c_{i})}^{2} + {(\sum_{i < n} c_{i} \cdot \operatorname{w}\left(p_{i}\right))}^{2} + {(\sum_{i < n} c_{i} \cdot \operatorname{x}\left(p_{i}\right))}^{2} + {(\sum_{i < n} c_{i} \cdot \operatorname{y}\left(p_{i}\right))}^{2} + {(\sum_{i < n} c_{i} \cdot \operatorname{z}\left(p_{i}\right))}^{2}}{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.kappa_spin_five_squares` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause says that the signed fidelity is half the dot product of the two vectors (1, w, x, y, z) with five rational entries. The second clause sums over the first n indices of a sequence p of spinors and a sequence c of rational weights. The spinors may repeat, the weights may have any sign, and both sides are 0 for n = 0.

The two clauses are Omega.LagrangeSchur.RationalSpinorGram.kernel_toRatio and energy_squares. The theorem does not mention the rank of a Gram matrix.

**Theorem 1.2 (Finite Gram energies are nonnegative).**

$$\forall p \in SpinorSequences,\; \forall c \in RationalSequences,\; \forall n \in \mathbb{N},\; 0 \le \sum_{i < n} \sum_{j < n} c_{i} \cdot c_{j} \cdot \operatorname{kappa}\left(p_{i}, p_{j}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.kappa_spin_gram_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here p is a sequence of spinors and c is a sequence of rational numbers, and the sums run over the first n indices. The spinors may repeat, the weights may have any sign, and the empty sum is included.

This is Omega.LagrangeSchur.RationalSpinorGram.kappa_spin_gram_nonnegative. It follows from the preceding theorem, because a sum of squares of rational numbers is nonnegative.

**Theorem 1.3 (Six coordinates whose dot product is the signed fidelity).**

$$\forall p \in Spinors, q \in Spinors,\; \operatorname{dot}\left(\operatorname{feature}\left(p\right), \operatorname{feature}\left(q\right)\right) = \operatorname{kappa}\left(p, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.feature_dot_eq_kappa_spin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equality is equality of rational numbers. The two constant entries contribute 1/2, and each pair of sum and difference contributes half the product of the matching coordinates.

This is Omega.LagrangeSchur.RationalSpinorFeatureSix.dot6_feature_toRatio.

**Theorem 1.4 (The two-sided action preserves the six-coordinate dot product).**

$$\forall a \in Spinors, b \in Spinors,\; \left(\forall p \in Spinors,\; \operatorname{act}\left(a, b, \operatorname{feature}\left(p\right)\right) = \operatorname{feature}\left(a \cdot p \cdot {\overline{b}}\right)\right) \land \left(\forall u \in SixVectors, v \in SixVectors,\; \operatorname{dot}\left(\operatorname{act}\left(a, b, u\right), \operatorname{act}\left(a, b, v\right)\right) = \operatorname{dot}\left(u, v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.bilateral_action_preserves_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map act(a, b) fixes the first two entries of a six-vector. It reads the other four as (w + x)/2, (w - x)/2, (y + z)/2 and (y - z)/2, multiplies the quaternion (w, x, y, z) by the unit quaternion of a on the left and by the conjugate of that of b on the right, and forms sums and differences again. The first clause says that on the coordinates of a spinor p this is the passage from p to a p conj(b). The second clause concerns all six-vectors with rational entries. Equality is entrywise equality of rational numbers.

The two clauses are Omega.LagrangeSchur.RationalSpinorFeatureSix.act6_feature6 and dot6_act6.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.bilateral_action_preserves_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.feature_dot_eq_kappa_spin`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.kappa_spin_five_squares`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram.kappa_spin_gram_nonnegative`
