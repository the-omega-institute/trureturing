# Classification of the marginal readings of quaternion cells

## Abstract

The marginal readings of N unit-quaternion cells are the mixtures of products of cell overlaps whose weights form a fair law, and the fair law is unique.

**Definition 1.1 (Mixture of products of cell overlaps).**

$$\operatorname{mixture}_{c}(x,y) = \sum_{S \subseteq \operatorname{Fin} N} c(S) \prod_{a \in S} \langle x_{a}, y_{a} \rangle$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real weights c on the sets of cells define a function of two configurations: the sum over all sets S of cells of c(S) times the product of the overlaps inner(x_a, y_a) over the cells a of S. The empty set contributes the constant c(empty set).

**Definition 1.2 (Fair law on the sets of cells).**

$$c(S) \geq 0,\quad \sum_{\{a\} \subseteq S \subseteq \operatorname{Fin} N} c(S) = \frac{1}{2},\quad \sum_{S \subseteq \operatorname{Fin} N \setminus \{a\}} c(S) = \frac{1}{2}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.IsFairLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Weights c on the sets of cells form a fair law when every weight is nonnegative and, for every cell a, the sets that contain a and the sets that do not contain a each have total weight 1/2. For N >= 1 these are exactly the joint laws of N random bits, each of which is fair: c(S) is the probability that the set of cells with bit one is S. For N = 0 the two sum conditions are empty and only nonnegativity remains.

**Theorem 1.3 (Gram forms of a product of cell overlaps).**

$$\forall S \subseteq \operatorname{Fin} N,\ \forall n \in \mathbb{N},\ \forall p:\operatorname{Fin} n \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})),\ \forall c:\operatorname{Fin} n \to \mathbb{R},\ 0 \le \sum_{i}\sum_{j} c_{i}c_{j} \prod_{a \in S} \langle p_{i}(a), p_{j}(a) \rangle$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.gram_prod_inner_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every set S of cells, the function of two configurations that multiplies the overlaps of the cells in S has nonnegative finite Gram forms. The proof is by induction on S. Writing the overlap of two quaternions as the sum of the products of their four coordinates turns the Gram form of a kernel times one more overlap into a sum of four Gram forms of the kernel, with coefficients multiplied by one coordinate.

**Theorem 1.4 (The flip configuration of ones).**

$$\forall A \subseteq \operatorname{Fin} N,\ \operatorname{signFlip}(A) = 1 \iff A = \emptyset$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.signFlip_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every set A of cells, the flip configuration of A is the configuration 1 exactly when A is empty. The flip configuration of the empty set is 1 in every cell. If a cell a lies in A, then the value of signFlip(A) in cell a is -1, whose real part is -1 and not 1.

**Theorem 1.5 (Value of a mixture at a flip configuration).**

$$\operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) = \sum_{S \subseteq \operatorname{Fin} N} c(S) (-1)^{\lvert \{a \in S \mid a \in A\} \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_one_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all weights c and every set A of cells, the mixture evaluated at the configuration 1 and the flip configuration of A is the sum of the weights c(S) with the signs (-1)^|S intersect A|. The overlap of 1 with the value of signFlip(A) in cell a is -1 if a lies in A and 1 otherwise, so the product over S is -1 raised to the number of cells of S that lie in A. No hypothesis on c is needed.

**Theorem 1.6 (Recovery of one weight from the flip values).**

$$\sum_{A \subseteq \operatorname{Fin} N} \sum_{B \subseteq \operatorname{Fin} N} (-1)^{\lvert \{a \in T \mid a \in A\} \rvert} (-1)^{\lvert \{a \in T \mid a \in B\} \rvert} \operatorname{mixture}_{c}(\operatorname{signFlip}(A),\operatorname{signFlip}(B)) = 4^{N} c(T)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.sum_flip_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all weights c and every set T of cells, the double sum over all pairs of flip configurations of the mixture, with the signs (-1)^|T intersect A| and (-1)^|T intersect B|, equals 4^N c(T). The value of the mixture at (signFlip(A), signFlip(B)) is the sum of c(S) times the signs of S against A and against B. The sign functions of the sets of cells are orthogonal: the sum over A of the product of the signs of S and of T against A is 2^N when S = T and 0 otherwise. Summing over A and over B therefore isolates c(T) with the factor 2^N 2^N = 4^N.

**Theorem 1.7 (Recovery of one weight from the base-point flip values).**

$$\sum_{A \subseteq \operatorname{Fin} N} (-1)^{\lvert \{a \in T \mid a \in A\} \rvert} \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) = 2^{N} c(T)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.sum_mixture_one_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all weights c and every set T of cells, the sum over the flip configurations of the mixture at 1 and signFlip(A), with the sign (-1)^|T intersect A|, equals 2^N c(T). The value at (1, signFlip(A)) is the sum of c(S) with the sign of S against A, and the orthogonality of the sign functions isolates c(T) with the factor 2^N. The weights are therefore given explicitly by the 2^N values at the base point: c(T) = 2^(-N) sum_A (-1)^|T intersect A| mixture_c(1, signFlip(A)).

**Theorem 1.8 (Translation invariance of a mixture).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \forall g, h, x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \operatorname{mixture}_{c}(g x h,g y h) = \operatorname{mixture}_{c}(x,y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real weights c on the sets of cells and all configurations g, h, x and y, the mixture at the translated configurations g x h and g y h, multiplied cell by cell, equals the mixture at x and y. The overlap of two unit quaternions is invariant under simultaneous left multiplication by g_a and right multiplication by h_a, so every product of cell overlaps is invariant. No hypothesis on c is needed.

**Theorem 1.9 (Gram forms of a mixture).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall n \in \mathbb{N},\ \forall p:\operatorname{Fin} n \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})),\ \forall c':\operatorname{Fin} n \to \mathbb{R},\ 0 \le \sum_{i}\sum_{j} c'_{i}c'_{j} \operatorname{mixture}_{c}(p_{i},p_{j})) \iff \forall S \subseteq \operatorname{Fin} N,\ 0 \le c(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.gram_nonneg_mixture_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real weights c on the sets of cells, every finite Gram form of the mixture is nonnegative exactly when every weight is nonnegative. If every weight is nonnegative, a Gram form of the mixture is the sum over S of c(S) times the Gram form of the product of the cell overlaps over S, which is nonnegative. Conversely, the Gram form at the 2^N flip configurations with the signs (-1)^|T intersect A| as coefficients equals 4^N c(T).

**Theorem 1.10 (The mixture of a fair law is a marginal reading).**

$$\operatorname{IsFairLaw}(c) \implies \operatorname{IsMarginalReading}(\operatorname{mixture}_{c})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.isMarginalReading_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For weights c that form a fair law, the mixture is a marginal reading. The overlap of unit quaternions is invariant under two-sided translation, so each product of overlaps is. The Gram forms of the mixture are nonnegative combinations of the Gram forms of products of overlaps. At the configuration 1 and the configuration 1[a -> v] every overlap outside cell a equals one, so the mixture equals the weight of the sets without a plus the weight of the sets with a times inner(1, v), which is (1 + inner(1, v))/2.

**Theorem 1.11 (The weights are determined by the mixture).**

$$\forall c, c':2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{mixture}_{c} = \operatorname{mixture}_{c'} \implies c = c'$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two families of weights on the sets of cells that define the same function of two configurations are equal. The signed double sum of the flip values recovers each weight multiplied by 4^N, which is not zero.

**Theorem 1.12 (Classification of the marginal readings).**

$$\operatorname{IsMarginalReading}(\kappa) \iff \exists! c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land \kappa = \operatorname{mixture}_{c}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.isMarginalReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real function kappa of two configurations of N unit-quaternion cells is a marginal reading exactly when it is the mixture of a fair law, and that fair law is unique. For N >= 1 the marginal readings therefore correspond one to one to the joint laws of N fair bits. For N >= 1 the tensor reading belongs to the law that puts weight 1/2 on the empty set and on the set of all cells.

A fair law gives a marginal reading, by the theorem on the mixture of a fair law.

Conversely, expand a marginal reading in its flip values and rewrite each weight 1 - k(x_a, y_a) as (1 - inner(x_a, y_a))/2 and each weight k(x_a, y_a) as (1 + inner(x_a, y_a))/2; expanding the products and summing over A gives the mixture with c(S) = 2^(-N) sum_A kappa(1, signFlip(A)) (-1)^|S intersect A|. Nonnegativity of c(T) follows from the Gram form of the reading at the 2^N flip configurations with the signs of T as coefficients, which equals 4^N c(T). The base-point condition at a cell a gives the two sums 1/2: with v = 1 the reading is one, and with v = -1 it is zero. Uniqueness is the injectivity of the mixture.

Gram nonnegativity cannot be dropped from the definition of a marginal reading. For N = 2 the two-cell reading with parameter 2 is invariant under two-sided translation and satisfies the base-point condition, but its expansion puts the negative weight -1/4 on two of the four sets of cells, so it is not the mixture of a fair law.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.IsFairLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.gram_nonneg_mixture_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.gram_prod_inner_nonneg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.isMarginalReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.isMarginalReading_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_injective`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_one_flip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.mixture_translate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.signFlip_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.sum_flip_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.sum_mixture_one_flip`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReading](MarginalReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionTwoPointHomogeneity](../QuaternionTwoPointHomogeneity.md)
