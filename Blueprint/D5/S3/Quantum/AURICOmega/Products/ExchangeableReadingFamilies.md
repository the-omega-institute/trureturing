# Consistent families of marginal readings

## Abstract

Families with one marginal reading for every number of unit-quaternion cells, in which a cell that is held equal can be removed, are exactly the averages of the independent-cell readings k + q (1 - k) over a probability measure on [-1, 1] with mean zero, and no other measure on the real line gives the same readings.

**Definition 1.1 (Consistent family).**

$$\operatorname{IsConsistentFamily}(f) \iff (\forall N \in \mathbb{N}, \operatorname{IsMarginalReading}(f_{N})) \land\ (\forall N \in \mathbb{N}, \forall a \in \operatorname{Fin} (N + 1),\ \forall x, y:\operatorname{Fin} (N + 1) \to \operatorname{unitary}(\mathbb{H}),\ x_{a} = y_{a} \implies f_{N + 1}(x,y) = f_{N}(x \circ \operatorname{succAbove}_{a},y \circ \operatorname{succAbove}_{a}))$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.IsConsistentFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A family f has one real function f_N of two configurations of N unit-quaternion cells for every N = 0, 1, 2, ... It is consistent when every f_N is a marginal reading and when, for two configurations of N + 1 cells that agree in some cell a, the value of f_(N+1) is the value of f_N at the other N cells, which succAbove_a lists in their order. The number of cells is arbitrary and the cell a may stand in any position. Independence of the order of the cells is not part of the definition; it is proved below.

Any position is needed. With k_a the reading and o_a the overlap of cell a, take f_0 = 1, f_1 = k_0 and f_N = (1 + o_0 o_1)/2 times the product of k_a over a >= 2 for N >= 2. These are marginal readings, and a last cell that is held equal can be removed. But f_3 is 1 when cells 0 and 1 are flipped and 0 when cells 0 and 2 are flipped, so it depends on the order of the cells. This example is checked by hand and not part of the formal statement.

**Definition 1.2 (Flip values of a family).**

$$\operatorname{flipValue}(f,k) = f_{k}(1,s_{\operatorname{Fin} k})$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.flipValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The flip value of order k is the value of f_k at the configuration of ones and the configuration with -1 in all k cells. It is one real number for every k, and the theorems below recover the whole family from this sequence.

**Definition 1.3 (Weights of a sequence on sets of cells).**

$$p_{m}(N,s) = (\frac{1}{2})^{N} w_{m}(N,s)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.momentWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here w_m(N, s) is the weight from the Hausdorff moment theorem on [-1, 1]: the expansion of (1 + q)^(N-s) (1 - q)^s with m_k in place of q^k. So p_m(N, s) is the expansion of ((1 + q)/2)^(N-s) ((1 - q)/2)^s with m_k in place of q^k, and it serves as the weight of one set of s among N cells. For N = 2 the empty set has weight (m_0 + 2 m_1 + m_2)/4, each single cell (m_0 - m_2)/4 and the set of both cells (m_0 - 2 m_1 + m_2)/4.

**Definition 1.4 (Fair moment sequence).**

$$\operatorname{IsFairMomentSequence}(m) \iff m_{0} = 1 \land m_{1} = 0 \land\ \forall N, s \in \mathbb{N}, s \le N \implies 0 \le p_{m}(N,s)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.IsFairMomentSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A real sequence is a fair moment sequence when it starts with 1, 0 and gives a nonnegative weight to every set of cells. None of the conditions follows from the others, as three sequences checked by hand show: 0, 0, 0, ... fails only the first, 1, 1, 1, ... only the second, and 1, 0, 2, 0, 0, ... only the third, with p_m(2, 1) = -1/4.

**Theorem 1.5 (Flipped cells are only counted).**

$$(\forall N \in \mathbb{N}, \forall a \in \operatorname{Fin} (N + 1),\ \forall x, y:\operatorname{Fin} (N + 1) \to \operatorname{unitary}(\mathbb{H}),\ x_{a} = y_{a} \implies f_{N + 1}(x,y) = f_{N}(x \circ \operatorname{succAbove}_{a},y \circ \operatorname{succAbove}_{a})) \implies\ \forall N \in \mathbb{N}, \forall A \subseteq \operatorname{Fin} N,\ f_{N}(1,s_{A}) = \operatorname{flipValue}(f,\lvert A \rvert)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.flip_eq_flipValue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a cell that is held equal can be removed in any position, the value of f_N at the configuration of ones and the flip configuration of a set A depends only on the number of cells of A. A cell outside A has the value 1 in both configurations; removing such cells one after another leaves |A| cells, all of them flipped. The f_N need not be marginal readings here.

**Theorem 1.6 (The weights of a sequence reproduce the sequence).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N \in \mathbb{N}, \forall A \subseteq \operatorname{Fin} N,\ \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))}(1,s_{A}) = m_{\lvert A \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.mixture_momentWeight_one_signFlip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give every set S of cells the weight p_m(N, |S|) and take the mixture of the products of cell overlaps. Its value is the image of the polynomial prod_a (k_a + (1 - k_a) X) under the linear functional that sends X^k to m_k. When the cells of A are flipped, k_a = 0 on A and k_a = 1 elsewhere, the polynomial is X^|A| and the value is m_|A|. No condition on m is needed.

**Theorem 1.7 (The mixtures of a sequence can be restricted).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \forall N \in \mathbb{N}, \forall a \in \operatorname{Fin} (N + 1),\ \forall x, y:\operatorname{Fin} (N + 1) \to \operatorname{unitary}(\mathbb{H}),\ x_{a} = y_{a} \implies \operatorname{mixture}_{(S \mapsto p_{m}(N + 1,\lvert S \rvert))}(x,y) = \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))}(x \circ \operatorname{succAbove}_{a},y \circ \operatorname{succAbove}_{a})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.mixture_momentWeight_succ_of_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the configurations agree in cell a, then k_a = 1 and the factor of cell a in the polynomial prod_a (k_a + (1 - k_a) X) is 1, so the polynomial is that of the other N cells. Again m is any real sequence.

**Theorem 1.8 (A fair moment sequence gives a consistent family).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \operatorname{IsFairMomentSequence}(m) \implies \operatorname{IsConsistentFamily}(N \mapsto \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The restriction property holds for every sequence. Nonnegative weights give nonnegative Gram forms, and every mixture is invariant under translation. If only cell a differs from the configuration of ones, the polynomial is k_a + (1 - k_a) X and the value is m_0 k_a + m_1 (1 - k_a), which is k_a because m_0 = 1 and m_1 = 0.

**Theorem 1.9 (The flip values determine the family).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, f_{N} = \operatorname{mixture}_{(S \mapsto p_{\operatorname{flipValue}(f)}(N,\lvert S \rvert))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.eq_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every member of a consistent family is the mixture with the weights of the sequence of flip values of the family. A marginal reading is determined by its values at the configuration of ones and the flip configurations, and at the flip configuration of A both sides equal the flip value of order |A|.

**Theorem 1.10 (The order of the cells does not matter).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, \forall \sigma \in \operatorname{Perm}(\operatorname{Fin} N),\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ f_{N}(x \circ \sigma,y \circ \sigma) = f_{N}(x,y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.comp_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Renumbering the cells does not change any reading of a consistent family, although the definition does not ask for this. The weight of a set of cells depends only on the number of its cells, so the mixture does not see the order.

**Theorem 1.11 (The flip values form a fair moment sequence).**

$$\operatorname{IsConsistentFamily}(f) \implies \operatorname{IsFairMomentSequence}(\operatorname{flipValue}(f))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isFairMomentSequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With no cell flipped, the one-cell member reads k(1, 1) = 1, and this is the flip value of order zero. The flip value of order one is k(1, -1) = 0. The weights are nonnegative because f_N is the mixture with these weights and has nonnegative Gram forms.

**Theorem 1.12 (When the mixtures of a sequence form a consistent family).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \operatorname{IsConsistentFamily}(N \mapsto \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))}) \iff \operatorname{IsFairMomentSequence}(m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_mixture_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flip values of the family of mixtures of a sequence m are the terms of m, so the two preceding results are converse to each other.

**Theorem 1.13 (Consistent families correspond to fair moment sequences).**

$$\forall f, \operatorname{IsConsistentFamily}(f) \iff\ \exists! m:\mathbb{N} \to \mathbb{R}, \operatorname{IsFairMomentSequence}(m) \land (\forall N \in \mathbb{N}, f_{N} = \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family is the sequence of its flip values and nothing else: a consistent family has exactly one fair moment sequence m with f_N the mixture for the weights p_m(N, |S|), and every fair moment sequence arises.

**Theorem 1.14 (The readings of a measure as mixtures of its moments).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \forall m:\mathbb{N} \to \mathbb{R},\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k}) \implies\ \forall N \in \mathbb{N}, \operatorname{exch}^{(N)}_{\mu} = \operatorname{mixture}_{(S \mapsto p_{m}(N,\lvert S \rvert))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.exchangeableReading_eq_mixture_momentWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reading exch^(N)_mu(x, y) is the average over mu of the independent-cell reading prod_a (k_a + q (1 - k_a)). For a finite measure carried by [-1, 1] it is the mixture with the weights of the moment sequence of mu. In the display m is the sequence of moments; the Lean statement inserts it directly. Both sides are mixtures and have the moment of order |A| as value at the flip configuration of A.

**Theorem 1.15 (When the readings of a measure form a consistent family).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ (\operatorname{IsConsistentFamily}(N \mapsto \operatorname{exch}^{(N)}_{\mu}) \iff \operatorname{toReal}(\mu(\mathbb{R})) = 1 \land \int q d\mu(q) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_exchangeableReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a measure carried by [-1, 1] the readings form a consistent family exactly when the total mass is one and the mean is zero; toReal(mu(R)) = 1 is the same as mu(R) = 1. The restriction property holds for every measure. By the earlier criterion for a single N the one-cell reading is a marginal reading only under these two conditions, and under them every member is one.

The point mass at q = 1 shows that the mean matters. It is a probability measure with mean one, and its readings are constant equal to 1 for every N, so its one-cell member is not the single-cell reading, which is 0 at 1 and -1. Twice the point mass at 0 has mean zero but mass two and gives the value 2 at equal configurations. These examples are checked by hand and not part of the formal statement.

**Theorem 1.16 (A measure gives the family exactly when its moments are the flip values).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \operatorname{IsConsistentFamily}(f) \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies\ ((\forall N \in \mathbb{N}, f_{N} = \operatorname{exch}^{(N)}_{\mu}) \iff (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = \operatorname{flipValue}(f,k)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.eq_exchangeableReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flip value of order k of the readings of mu is the k-th moment of mu. Conversely, if the moments are the flip values, the moment of order zero is 1, so mu is a probability measure, and the reading of N cells is the mixture with the weights of this common sequence. Neither the mass nor the mean of mu is assumed.

**Theorem 1.17 (Fair moment sequences are moments of mean-zero laws).**

$$\forall m:\mathbb{N} \to \mathbb{R},\ \operatorname{IsFairMomentSequence}(m) \iff\ m_{1} = 0 \land \exists! \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) = 1 \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land (\forall k \in \mathbb{N}, \int q^{k} d\mu(q) = m_{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isFairMomentSequence_iff_existsUnique_measure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Felix Hausdorff (1923). *Momentprobleme für ein endliches Intervall*. DOI: [10.1007/BF01175684](https://doi.org/10.1007/BF01175684).

*Commentary.*

This is the Hausdorff moment theorem on [-1, 1] for probability measures, proved in the module D5/S3/Analysis/HausdorffMomentInterval, together with the condition m_1 = 0 on the mean. The factor 2^(-N) between the two kinds of weights does not change their sign.

**Theorem 1.18 (Every measure that gives the family is carried by [-1, 1]).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall \nu \in \operatorname{Measure}(\mathbb{R}), (\forall N \in \mathbb{N}, f_{N} = \operatorname{exch}^{(N)}_{\nu}) \implies \nu(\mathbb{R} \setminus [-1, 1]) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.ae_mem_Icc_of_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nothing is assumed about the measure nu on the real line, neither finite mass nor a bounded carrier. The member of zero cells is the constant one, so nu has total mass one. If every cell reads k = 1/2, the member of N cells is the N-th moment of (1 + q)/2, which is positive and at most 1 for a consistent family. An integral that does not exist counts as 0, so these moments exist, and because they stay bounded, |(1 + q)/2| <= 1 almost everywhere. Hence q is bounded, its moments exist, and they are the flip values. Those of even order are at most 1, which forces |q| <= 1 almost everywhere.

**Theorem 1.19 (Every consistent family comes from exactly one measure).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \exists \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) = 1 \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land \int q d\mu(q) = 0 \land\ \forall \nu \in \operatorname{Measure}(\mathbb{R}), ((\forall N \in \mathbb{N}, f_{N} = \operatorname{exch}^{(N)}_{\nu}) \iff \nu = \mu)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.exists_measure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edwin Hewitt and Leonard J. Savage (1955). *Symmetric measures on Cartesian products*. DOI: [10.1090/S0002-9947-1955-0076206-8](https://doi.org/10.1090/S0002-9947-1955-0076206-8).

*Commentary.*

A consistent family is the family of readings of a probability measure mu with mean zero carried by [-1, 1]. The uniqueness holds among all measures on the real line, not only among probability measures on the interval: a measure nu gives the readings of the family exactly when nu = mu. The member of zero cells fixes the total mass of nu, and the bounded moments of (1 + q)/2 and of q force nu to be carried by [-1, 1]. There the moments, which are the flip values, determine the measure.

**Theorem 1.20 (Consistent families are the mean-zero laws on [-1, 1]).**

$$\forall f, \operatorname{IsConsistentFamily}(f) \iff\ \exists \mu \in \operatorname{Measure}(\mathbb{R}), \mu(\mathbb{R}) = 1 \land \mu(\mathbb{R} \setminus [-1, 1]) = 0 \land \int q d\mu(q) = 0 \land\ \forall \nu \in \operatorname{Measure}(\mathbb{R}), ((\forall N \in \mathbb{N}, f_{N} = \operatorname{exch}^{(N)}_{\nu}) \iff \nu = \mu)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_iff_exists_measure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edwin Hewitt and Leonard J. Savage (1955). *Symmetric measures on Cartesian products*. DOI: [10.1090/S0002-9947-1955-0076206-8](https://doi.org/10.1090/S0002-9947-1955-0076206-8).

*Commentary.*

The consistent families are exactly the families f_N(x, y) = integral of prod_a (k_a + q (1 - k_a)) d mu(q) for a probability measure mu on [-1, 1] with mean zero, and no other measure on the real line gives the same readings. In words: one number q is drawn from mu, the factors k_a + q (1 - k_a) of the cells are multiplied with this q, and the result is averaged. For q < 0 a single factor can be negative, so a factor is not a probability.

A close classical result is de Finetti's theorem in the form of Hewitt and Savage (1955): under a regularity hypothesis on the factor, a probability measure on the product of a sequence of copies that is invariant under permutations of finitely many factors is a mixture of product measures. Here the objects are readings, kernels on configurations of quaternion cells, permutation invariance is not assumed but follows from the restriction property, and the mixing measure is on [-1, 1] and has mean zero. The proof uses the Hausdorff moment theorem and not the theorem of Hewitt and Savage.

Examples checked by hand and not part of the formal statement. The point mass at 0 gives the product reading prod_a k_a, with the flip values 1, 0, 0, ... The fair coin on {-1, 1} gives the tensor reading (1 + prod_a inner(x_a, y_a))/2, because the factor k + q (1 - k) is 1 for q = 1 and 2k - 1 = inner(x_a, y_a) for q = -1; its flip values are 1, 0, 1, 0, 1, ... For one cell both are k. The module D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers proves what the flip value of order two decides about a family.

A single marginal reading need not belong to a consistent family. For two cells (inner(x_0, y_0) + inner(x_1, y_1))/2 is a marginal reading, the mixture with weight 1/2 on each single cell. Its value with both cells flipped is -1, but in a consistent family this value is the integral of q^2 and cannot be negative. This is also checked by hand.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.IsConsistentFamily`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.IsFairMomentSequence`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.ae_mem_Icc_of_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.comp_perm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.eq_exchangeableReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.eq_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.exchangeableReading_eq_mixture_momentWeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.exists_measure`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.flipValue`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.flip_eq_flipValue`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_exchangeableReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_iff_exists_measure`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isConsistentFamily_mixture_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isFairMomentSequence`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.isFairMomentSequence_iff_existsUnique_measure`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.mixture_momentWeight_one_signFlip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.mixture_momentWeight_succ_of_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.momentWeight`
- Dependency: [D5/S3/Analysis/HausdorffMomentInterval](../../../Analysis/HausdorffMomentInterval.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings](ExchangeableReadings.md)
