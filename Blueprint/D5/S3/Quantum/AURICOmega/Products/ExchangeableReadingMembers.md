# Feature rank and named members of the mixtures

## Abstract

For a probability measure mu with mean zero carried by [-1, 1], the mixture over mu of independent-cell readings of N >= 1 cells has least feature dimension 5^N, or 1 + 4^N when mu gives no mass to (-1, 1); it is the tensor or the product reading exactly in the stated cases, and the two-point law gives the iterated two-cell rule.

**Definition 1.1 (Two-point law with parameter epsilon).**

$$\mu_{\varepsilon} = \frac{\varepsilon}{1 + \varepsilon} \delta_{1} + \frac{1}{1 + \varepsilon} \delta_{-\varepsilon},\quad \varepsilon \in \mathbb{R}_{\ge 0}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.twoPointLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here exch^(N)_mu is the mixture over a measure mu of the independent-cell readings ind_q(x, y), the product over the cells of k(x_a, y_a) + q (1 - k(x_a, y_a)), both defined in the module on mixtures of independent-cell readings, and a measure is carried by a set when the complement of the set has measure zero. For a nonnegative real epsilon the law puts mass epsilon/(1 + epsilon) at the point 1 and mass 1/(1 + epsilon) at the point -epsilon. For epsilon = 0 it is the point mass at 0, and for epsilon = 1 it is the fair law on {-1, 1}. Its mean is (epsilon - epsilon)/(1 + epsilon) = 0 and its second moment is (epsilon + epsilon^2)/(1 + epsilon) = epsilon; these two moments are checked by hand and not part of the formal statement, and the mean also follows from the theorems below, as explained there.

**Theorem 1.2 (The two-point law is a probability measure).**

$$\forall \varepsilon \in \mathbb{R}_{\ge 0},\ \mu_{\varepsilon}(\mathbb{R}) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.isProbabilityMeasure_twoPointLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two masses epsilon/(1 + epsilon) and 1/(1 + epsilon) add up to one. The statement is an instance, so the probability-measure hypotheses of the theorems below are found automatically for the two-point law.

**Theorem 1.3 (Positive weights of a measure with mass in (-1, 1)).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies 0 < \mu((-1, 1)) \implies\ \forall a, b \in \mathbb{N}, 0 < \int (\frac{1 + q}{2})^{a} (\frac{1 - q}{2})^{b} d\mu(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.integral_weight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let mu be a finite measure carried by [-1, 1]. The function ((1 + q)/2)^a ((1 - q)/2)^b lies between 0 and 1 on [-1, 1], so it is integrable, and it is positive on (-1, 1). If mu gives positive mass to (-1, 1), its integral is positive. For a + b = N this integral is the weight of a set of b among N cells in the mixture expansion. Mean zero and mass one are not needed.

Two hypotheses are necessary, as examples checked by hand show; they are not part of the formal statement. The point mass at 1 gives no mass to (-1, 1), and for a = 0 and b = 1 its integral is 0. The sum of the point masses at 0 and 3 is not carried by [-1, 1], and for a = 0 and b = 1 its integral is 1/2 - 1 = -1/2.

**Theorem 1.4 (Least feature dimension).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) = 1 \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \int q d\mu(q) = 0 \implies 1 \le N \implies\ \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \operatorname{exch}^{(N)}_{\mu}(x,y) = \langle \varphi(x), \varphi(y) \rangle\}\ \operatorname{ite}(\mu((-1, 1)) = 0, 1 + 4^{N}, 5^{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_least_feature_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a probability measure with mean zero carried by [-1, 1] and at least one cell, the least dimension of a real Euclidean space carrying a feature map of the reading is 1 + 4^N if mu gives no mass to the open interval (-1, 1), and 5^N otherwise. If mu gives positive mass to (-1, 1), every weight of the mixture expansion is an integral of the form in the previous theorem (by the mixture expansion of the module on mixtures of independent-cell readings), so every weight is positive and the least feature dimension of a mixture, the sum of 4^|S| over the sets of positive weight, is (1 + 4)^N. If mu gives no mass to (-1, 1), it is carried by {-1, 1}, the mean condition forces the masses 1/2 and 1/2, and the reading is the tensor reading, whose least feature dimension is 1 + 4^N.

The hypotheses N >= 1 and mean zero are necessary: for N = 0 the reading is the constant one, of least dimension 1, while the formula gives 2 for the fair law on {-1, 1}; the point mass at 1 is a probability measure without mass in (-1, 1) whose reading is the constant one, again of least dimension 1. The support hypothesis is necessary as well, since for N = 2 the law (delta_(-2) + delta_2)/2 gives the weight -3/4 to each single cell and then no feature map exists. Mass one is used only to identify the case without mass in (-1, 1); a positive multiple of a law has the same least feature dimension. These examples and the last remark are checked by hand and not part of the formal statement.

**Theorem 1.5 (When the mixture is the tensor reading).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) = 1 \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \int q d\mu(q) = 0 \implies\ (\operatorname{exch}^{(N)}_{\mu} = \operatorname{tensorReading}_{N} \iff N \le 1 \lor \mu((-1, 1)) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_eq_tensorReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor reading (1 + product of the overlaps inner(x_a, y_a))/2 is the reading of the fair law on {-1, 1}, half mass at -1 and half mass at 1. For a probability measure with mean zero carried by [-1, 1], the reading of N cells is the tensor reading exactly when N <= 1 or mu gives no mass to (-1, 1). For N <= 1 every such mu gives the product of the single-cell readings, which for at most one cell is also the tensor reading. For N >= 2 a measure with mass in (-1, 1) has least feature dimension 5^N, larger than the 1 + 4^N of the tensor reading. Without the support hypothesis the criterion fails: (delta_(-2) + delta_2)/2 gives no mass to (-1, 1) but has weight -3/4 on single cells for N = 2, while the tensor reading has weight zero there; this is checked by hand and not part of the formal statement.

**Theorem 1.6 (When the mixture is the product reading).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) = 1 \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \int q d\mu(q) = 0 \implies\ (\operatorname{exch}^{(N)}_{\mu} = \operatorname{productReading}_{N} \iff N \le 1 \lor \mu(\mathbb{R} \setminus \{0\}) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_eq_productReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product reading, the product of the single-cell readings, is the reading of the point mass at 0. For a probability measure with mean zero carried by [-1, 1], the reading of N cells is the product reading exactly when N <= 1 or mu is carried by 0, written in Lean as: almost every q is 0. For N >= 2 the flip value at two cells is the second moment of mu, while the product reading is zero there, and a second moment zero forces q = 0 almost everywhere. For N <= 1 total mass one and mean zero already give the product reading; without them it fails, for instance the point mass at 1 reads the constant one.

**Theorem 1.7 (The two-point law is carried by [-1, 1] exactly when epsilon <= 1).**

$$\forall \varepsilon \in \mathbb{R}_{\ge 0},\ \mu_{\varepsilon}(\mathbb{R} \setminus [-1, 1]) = 0 \iff \varepsilon \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.ae_mem_Icc_twoPointLaw_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The point 1 always lies in [-1, 1], and the point -epsilon, which carries the positive mass 1/(1 + epsilon), lies in [-1, 1] exactly when epsilon <= 1.

**Theorem 1.8 (The iterated two-cell rule is the reading of the two-point law).**

$$\forall \varepsilon \in \mathbb{R}_{\ge 0},\ \forall N \in \mathbb{N},\ \operatorname{exch}^{(N)}_{\mu_{\varepsilon}} = \kappa^{(N)}_{\varepsilon}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_twoPointLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here kappa^(N)_epsilon is the two-cell rule F_epsilon(a, b) = a b + epsilon (1 - a)(1 - b) folded over the single-cell readings of the N cells. For epsilon >= 0 it is the reading of the two-point law mu_epsilon. The law integrates the independent-cell reading to (epsilon ind_1 + ind_(-epsilon))/(1 + epsilon); ind_1 is the constant one, and ind_(-epsilon) is the product of k_a - epsilon (1 - k_a), which is the closed form (epsilon + that product)/(1 + epsilon) of the folded rule.

How this connects to the criterion for marginal readings, checked by hand and not part of the formal statement: the two-point law is a probability measure, it is carried by [-1, 1] exactly when epsilon <= 1, and its mean is the flip value of one cell, which by this theorem is k(1, -1) = 0. So for 0 <= epsilon <= 1 the criterion for marginal readings of the module on mixtures of independent-cell readings shows that the folded rule gives a marginal reading for every number of cells; this is the backward direction of the classification of the folded rule in the module on repeated use of the two-cell rule, obtained here from a different argument. For epsilon > 1 the law is not carried by [-1, 1] and this route says nothing; the folded rule is then not a marginal reading for two cells.

The three named members of the family: the point mass at 0 gives the product reading, the fair law on {-1, 1} gives the tensor reading, and the two-point law mu_epsilon gives the folded two-cell rule; mu_0 is the point mass at 0 and mu_1 is the fair law, matching the folded rule at epsilon = 0 and epsilon = 1. For N <= 1 all three readings coincide.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.ae_mem_Icc_twoPointLaw_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_eq_productReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_eq_tensorReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_least_feature_rank`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.exchangeableReading_twoPointLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.integral_weight_pos`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.isProbabilityMeasure_twoPointLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.twoPointLaw`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings](ExchangeableReadings.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading](IteratedTwoCellReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank](MarginalReadingFeatureRank.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/QuaternionProductFeatureRank](QuaternionProductFeatureRank.md)
