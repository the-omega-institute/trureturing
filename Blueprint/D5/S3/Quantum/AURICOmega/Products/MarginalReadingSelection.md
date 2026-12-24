# Selection principles for marginal readings

## Abstract

Among the marginal readings of N >= 1 unit-quaternion cells, zero inheritance selects the product reading and identified zero partners select the tensor reading.

**Theorem 1.1 (The product reading is a marginal reading).**

$$\forall N \in \mathbb{N},\ \operatorname{IsMarginalReading}(P_{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.isMarginalReading_productReading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A configuration assigns a unit quaternion to each of N cells, and k(u, v) = (1 + inner(u, v))/2 is the single-cell reading. The product reading P_N(x, y) = prod_a k(x_a, y_a) multiplies the single-cell readings of all cells; for N = 0 it is the constant 1. It is a marginal reading for every N. Expanding the product shows that it is the mixture of the uniform weights 2^(-N) on all sets of cells, which is invariant under two-sided translation and has nonnegative Gram forms because all weights are nonnegative. At the base point every cell other than a contributes k(1, 1) = 1, so P_N(1, 1[a -> v]) = k(1, v).

**Theorem 1.2 (Zero inheritance selects the product reading).**

$$1 \le N \implies \operatorname{IsMarginalReading}(\kappa) \implies ((\forall a \in \operatorname{Fin} N, \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ k(x_{a},y_{a}) = 0 \implies \kappa(x,y) = 0) \iff\ (\forall A \subseteq \operatorname{Fin} N, 2 \le \lvert A \rvert \implies \kappa(1,\operatorname{signFlip}(A)) = 0) \iff \kappa = P_{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.tfae_zeroInheritance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N >= 1 and let kappa be a marginal reading of N cells. Zero inheritance means that a cell whose single-cell reading vanishes forces the whole reading to vanish: kappa(x, y) = 0 whenever k(x_a, y_a) = 0 for some cell a. The theorem says that this holds exactly when kappa is the product reading P_N, and exactly when every flip configuration signFlip(A) with at least two cells reads zero against the configuration 1 of ones. The flips of a single cell need no assumption: every marginal reading gives kappa(1, signFlip({a})) = k(1, -1) = 0.

A marginal reading is the sum over all sets A of its flip value kappa(1, signFlip(A)) times the product of k(x_a, y_a) over the cells outside A and of 1 - k(x_a, y_a) over the cells in A. When every nonempty flip reads zero only the empty set remains, with flip value kappa(1, 1) = 1, and the sum is P_N. Conversely a vanishing factor makes the product vanish.

No condition on the flips of two or more cells can be left out. For N = 3 the weights (1 + (-1)^|S| t)/8 on the sets S of cells, with -1 <= t <= 1, form a fair law; the corresponding marginal reading reads zero at every flip of one or two cells and reads t at the flip of all three cells, so it is the product reading only for t = 0. In the same way, for any set A_0 of at least two cells the weights 2^(-N) (1 + t (-1)^|S cap A_0|) give a marginal reading whose only nonzero flip value besides kappa(1, 1) is t at A_0. These examples are checked by hand and are not part of the formal statement.

The bound N >= 1 is needed. For N = 0 there is only one configuration, every nonnegative constant is a marginal reading, the first two conditions are vacuous, and the product reading is the constant 1; the constant 2 satisfies the first two conditions and is not the product reading. For one cell the product and tensor readings coincide, both equal to k(x_0, y_0), and every marginal reading of one cell is this reading.

**Theorem 1.3 (Every configuration has a zero partner).**

$$\operatorname{IsMarginalReading}(\kappa) \implies \forall x:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \forall a \in \operatorname{Fin} N,\ \kappa(x,x \cdot \operatorname{signFlip}(\{a\})) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.eq_zero_mul_signFlip_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zero partner of a configuration x under a reading kappa is a configuration y with kappa(x, y) = 0. For a marginal reading, flipping one cell a of x, that is, multiplying x cellwise by signFlip({a}), gives a zero partner of x. Translation on the left by x^(-1) reduces the claim to kappa(1, signFlip({a})), and the base-point condition gives k(1, -1) = 0. So for N >= 1 every configuration has a zero partner.

**Theorem 1.4 (Identified zero partners select the tensor reading).**

$$1 \le N \implies \operatorname{IsMarginalReading}(\kappa) \implies ((\forall x, y, y':\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa(x,y) = 0 \implies \kappa(x,y') = 0 \implies \kappa(y,y') = 1) \iff\ (\forall y, y':\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa(1,y) = 0 \implies \kappa(1,y') = 0 \implies \kappa(y,y') = 1) \iff\ (\exists a \in \operatorname{Fin} N, \forall b \in \operatorname{Fin} N,\ \kappa(\operatorname{signFlip}(\{a\}),\operatorname{signFlip}(\{b\})) = 1) \iff \kappa = \tau_{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.tfae_zeroPartner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N >= 1 and let kappa be a marginal reading of N cells. The following are equivalent: any two zero partners of any configuration read one against each other; any two zero partners of the configuration 1 of ones read one against each other; some single-cell flip signFlip({a}) reads one against every single-cell flip signFlip({b}); kappa is the tensor reading tau_N(x, y) = (1 + prod_a inner(x_a, y_a))/2. The third condition is the weakest: it concerns only the N values kappa(signFlip({a}), signFlip({b})) for one fixed cell a.

Write kappa as the mixture of its fair law c. Translating by signFlip({a}) turns the third condition into kappa(1, signFlip({a} symmetric difference {b})) = 1. Since the weights are nonnegative and sum to one, this forces c(S) = 0 for every set S that contains exactly one of a and b. Every set other than the empty set and the set of all cells separates a from some cell b, so c lives on these two sets, each with weight 1/2, which is the law of the tensor reading. Conversely 2 tau_N - 1 has nonnegative Gram forms, takes the value 1 on the diagonal and -1 at a configuration and its zero partners; the Gram forms at (x, y, y') with coefficients (2, 1, 1) and at (y, y') with coefficients (1, -1) force tau_N(y, y') = 1.

The bound N >= 1 is needed. For N = 0 every nonnegative constant is a marginal reading; a positive constant such as 2 never vanishes, so it satisfies the first two conditions vacuously. The third condition fails because there is no cell a to choose, and the fourth fails because the tensor reading of zero cells is the constant 1. For one cell the tensor reading equals the product reading k(x_0, y_0). For N >= 2 the product reading is not the tensor reading: two different single-cell flips read zero against each other under P_N.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.eq_zero_mul_signFlip_singleton`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.isMarginalReading_productReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.tfae_zeroInheritance`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection.tfae_zeroPartner`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/QuaternionProductFeatureRank](QuaternionProductFeatureRank.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization](TensorReadingCharacterization.md)
