# Mixtures of independent-cell readings

## Abstract

Averaging over a measure mu on the parameter q the readings of N unit-quaternion cells that read k + q (1 - k) independently gives a reading whose flip values are the moments of mu; for mu carried by [-1, 1] it is a marginal reading exactly when N = 0 or mu is a probability measure with mean zero.

**Definition 1.1 (Independent-cell reading with parameter q).**

$$\operatorname{ind}_{q}(x,y) = \prod_{a \in \operatorname{Fin} N} (k(x_{a},y_{a}) + q (1 - k(x_{a},y_{a})))$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.independentReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here k(x_a, y_a) = (1 + inner(x_a, y_a))/2 is the single-cell reading of cell a, and q is a real number. Each cell is read on its own by k + q (1 - k) and the cells are multiplied, as for independent cells. For q = 0 this is the product reading, for q = 1 it is the constant one, and for q = -1 each factor is 2k - 1 = inner(x_a, y_a). Writing k + q (1 - k) = (1 + q)/2 + (1 - q)/2 inner(x_a, y_a) and expanding the product, the reading is the mixture of products of cell overlaps whose weight on a set S of cells is ((1 + q)/2)^(N - |S|) ((1 - q)/2)^|S|: for -1 <= q <= 1 each cell independently keeps its overlap with probability (1 - q)/2. This expansion is used in the proofs below; as a separate identity it is checked by hand and not part of the formal statement.

**Definition 1.2 (Mixture over a measure on the parameter).**

$$\operatorname{exch}^{(N)}_{\mu}(x,y) = \int \operatorname{ind}_{q}(x,y) d\mu(q)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a measure mu on the real line and configurations x and y of N cells, the reading exch^(N)_mu(x, y) is the Bochner integral of the independent-cell reading over the parameter q. In words: pick one number q from mu, let every cell independently read k + q (1 - k), and average over q. The same q is shared by all cells, so for a measure that is not a point mass the cells are correlated through q. The integral follows the Bochner convention: a function that is not integrable has integral zero. For a finite measure carried by [-1, 1] the integrand is a polynomial in q of degree at most N and is integrable. In the displays below, a measure is carried by a set when the complement of the set has measure zero, which is how Lean's almost-every statements such as: almost every q lies in [-1, 1], are written out.

**Theorem 1.3 (The order of the cells does not matter).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \forall \sigma \in \operatorname{Perm}(\operatorname{Fin} N),\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \operatorname{exch}^{(N)}_{\mu}(x \circ \sigma,y \circ \sigma) = \operatorname{exch}^{(N)}_{\mu}(x,y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_comp_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every measure, renumbering the cells by a permutation sigma does not change the reading. For each q the independent-cell reading is a product over the cells, and a product does not depend on the order of its factors; the integral over q keeps this. No hypothesis on mu is needed.

**Theorem 1.4 (Dropping a cell that reads one).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \forall a \in \operatorname{Fin} (N + 1),\ \forall x, y:\operatorname{Fin} (N + 1) \to \operatorname{unitary}(\mathbb{H}),\ x_{a} = y_{a} \implies \operatorname{exch}^{(N + 1)}_{\mu}(x,y) = \operatorname{exch}^{(N)}_{\mu}(x \circ \operatorname{succAbove}_{a},y \circ \operatorname{succAbove}_{a})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_succ_of_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the two configurations of N + 1 cells agree in cell a, the reading is the reading of the other N cells, which succAbove_a lists in their order. The cell a reads k(x_a, x_a) = 1, and its factor in the independent-cell reading is 1 + q (1 - 1) = 1 for every q, so it drops out before the integral is taken. Together with the order invariance this says that the readings exch^(N)_mu for N = 0, 1, 2, ... form one consistent family: a cell that reads one can be removed anywhere. No hypothesis on mu is needed.

**Theorem 1.5 (Flip values are the moments).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \forall A \subseteq \operatorname{Fin} N,\ \operatorname{exch}^{(N)}_{\mu}(1,s_{A}) = \int q^{\lvert A \rvert} d\mu(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_one_signFlip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flip configuration s_A is -1 on the cells of A and 1 elsewhere. Against the configuration of ones a cell of A reads k(1, -1) = 0 and contributes the factor q, and every other cell reads one and contributes the factor 1. So the independent-cell reading is q^|A| and the reading is the moment of order |A| of mu, with the Bochner convention when q^|A| is not integrable. No hypothesis on mu is needed for this formula. For a finite measure carried by [-1, 1] the reading is affine in each single-cell reading separately, so it is determined by its values on the 2^N corners where every cell reads 0 or 1, and these corner values are exactly the moments; the next three theorems use this.

**Theorem 1.6 (Mixture expansion).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ \operatorname{exch}^{(N)}_{\mu} = \operatorname{mixture}_{(S \mapsto \int (\frac{1 + q}{2})^{N - \lvert S \rvert} (\frac{1 - q}{2})^{\lvert S \rvert} d\mu(q))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_eq_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite measure carried by [-1, 1] the reading is the mixture of products of cell overlaps whose weight on a set S of cells is the average over mu of the weight ((1 + q)/2)^(N - |S|) ((1 - q)/2)^|S| of the independent-cell reading. The two hypotheses only make each weight integrable, so that the integral of the finite sum is the sum of the integrals. They cannot simply be dropped: for the measure with infinite mass at 0 plus a unit mass at 1 and one cell with k = 0, the reading is the integral of q, which is 1, while every weight is a non-integrable function and the mixture is 0; this example is checked by hand and not part of the formal statement. The weights are nonnegative because (1 + q)/2 and (1 - q)/2 are nonnegative on [-1, 1].

**Theorem 1.7 (The reading of N cells knows exactly the moments up to order N).**

$$\forall N \in \mathbb{N},\ \forall \mu, \nu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \nu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \nu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ (\operatorname{exch}^{(N)}_{\mu} = \operatorname{exch}^{(N)}_{\nu} \iff \forall m \le N, \int q^{m} d\mu(q) = \int q^{m} d\nu(q))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two finite measures carried by [-1, 1] give the same reading of N cells exactly when their moments of order 0 to N agree. If the readings agree, so do their flip values, and the flip value at a set of m cells is the m-th moment. Conversely the reading is the combination of its flip values with the products of k(x_a, y_a) and 1 - k(x_a, y_a) as coefficients, one product for each set of flipped cells; this follows from the mixture expansion and the flip expansion of a mixture. So the moments up to order N determine the reading.

Consequences, checked by hand and not part of the formal statement. The fair law on {-1, 1} and the law with mass 1/4 at -1, 1/2 at 0 and 1/4 at 1 have the same moments of order 0 and 1 but second moments 1 and 1/2, so their readings agree for one cell and differ for two. The hypotheses only provide integrability: for the Cauchy law and the point mass at 0 the Bochner moments of order 0 and 1 are 1 and 0 for both, but for one cell with k = 1/2 the Cauchy reading is the integral of a non-integrable function, 0, while the point mass gives 1/2.

The readings of all numbers of cells together determine a finite measure mu carried by [-1, 1], because its moments do. This is not proved in this module. In the module D5/S3/Analysis/HausdorffMomentInterval the uniqueness is measure_eq_of_moments_eq, and for probability measures it is part of existsUnique_probabilityMeasure_iff.

**Theorem 1.8 (Nonnegative readings).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ ((\forall x, y, 0 \le \operatorname{exch}^{(N)}_{\mu}(x,y)) \iff \forall m \le N, 0 \le \int q^{m} d\mu(q))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite measure carried by [-1, 1] the reading of N cells is nonnegative on all pairs of configurations exactly when the moments of order 0 to N are nonnegative. The flip values are the moments, which gives one direction. For the other, the reading is the combination of the moments with products of the numbers k(x_a, y_a) and 1 - k(x_a, y_a), which lie in [0, 1]. For example the point mass at -1 has first moment -1, and its reading of one cell is 2k - 1 = inner(x, y), which is negative at x = 1 and y = -1. The hypotheses are used only for integrability.

**Theorem 1.9 (When the mixture is a marginal reading).**

$$\forall N \in \mathbb{N},\ \forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ (\operatorname{IsMarginalReading}(\operatorname{exch}^{(N)}_{\mu}) \iff N = 0 \lor (\operatorname{toReal}(\mu(\mathbb{R})) = 1 \land \int q d\mu(q) = 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.isMarginalReading_exchangeableReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a measure carried by [-1, 1] the reading of N cells is a marginal reading exactly when N = 0, or mu has total mass one and mean zero; toReal(mu(R)) = 1 is the same as mu(R) = 1, since an infinite mass has real value 0. No finiteness hypothesis is needed. The reading is invariant under translation for every mu, because every single-cell reading is. At two equal configurations the reading is mu(R) as a real number, so the base-point condition forces mass one, and then mu is finite. At the configuration of ones against a configuration that differs from it in one cell, where that cell reads k, the reading of a finite mu is mu(R) k + (mean of mu) (1 - k); this equals k for every k exactly when the mass is one and the mean is zero. When the mass is one, the measure is finite, the mixture expansion applies, the weights are nonnegative on [-1, 1], and nonnegative weights give nonnegative Gram forms. For N = 0 the reading is the constant mu(R) as a real number, which has nonnegative Gram forms, and the other two conditions are empty.

The support hypothesis is necessary. The law (delta_(-2) + delta_2)/2 has mass one and mean zero, so the base-point condition holds, but for two cells its weights are 5/4 on the empty set and on the set of both cells and (1 - 4)/4 = -3/4 on each single cell. On the four flip configurations the Gram form with the signs (-1)^|{0} meet A| equals 16 times -3/4, that is -12, so the reading is not a marginal reading. This example is checked by hand with exact arithmetic and not part of the formal statement.

Conversely, every family of marginal readings, one for each number of cells, that is consistent under dropping a cell that reads one arises in this way from a probability measure on [-1, 1] with mean zero, and no other measure on the real line gives the same readings. This is not proved in this module; it is isConsistentFamily_iff_exists_measure in the module D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_comp_perm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_eq_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_nonneg_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_one_signFlip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.exchangeableReading_succ_of_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.independentReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.isMarginalReading_exchangeableReading_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalComparison](MarginalComparison.md)
