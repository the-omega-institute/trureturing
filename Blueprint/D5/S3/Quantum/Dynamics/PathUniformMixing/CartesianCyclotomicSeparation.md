# Cyclotomic separation for two path factors

## Abstract

The positive frequencies of a power-of-two path are linearly independent together with the constant one over every odd-conductor cyclotomic field.

**Definition 1.1 (Cyclotomic subfield).**

$$\forall b \in \mathbb{N},\; L_{b} = \mathbb{Q}(\zeta_{b})$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.cyclotomicSubfield` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural number b, the subfield of the complex numbers is generated over the rationals by ζ_b = exp(2πi/b). For b positive, this root has order b.

**Definition 1.2 (Positive mode labels).**

$$\forall q \in \mathbb{N},\; \operatorname{PositiveIndex}\left(q\right) = \{r \in \mathbb{N} \mid 1 \leq r \leq \operatorname{floor}\left(\frac{q}{2}\right) - 1\}$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.PositiveIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The labels are natural numbers. For even q, they index the positive adjacency eigenvalues of the path with q − 1 vertices.

**Definition 1.3 (Positive path frequencies).**

$$\forall q \in \mathbb{N},\; \forall r \in \operatorname{PositiveIndex}\left(q\right),\; \operatorname{theta}\left(q, r\right) = 2 \operatorname{cos}\left(\frac{\pi r}{q}\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.positiveFrequency` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The angle for label r is πr/q.

Let a be a natural number, q = 2^a, and b be an odd natural number. Write L for the cyclotomic subfield of conductor b.

**Theorem 1.4 (Independence over the right cyclotomic field).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \operatorname{Odd}\left(b\right) \Rightarrow \operatorname{LinearIndependent}\left(L_{b}, (1, (\operatorname{theta}\left(2^{a}, r\right))_{r \in \operatorname{PositiveIndex}\left(2^{a}\right)})\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.one_and_positive_frequencies_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family is indexed by the positive mode labels and one extra index for the constant 1. For ζ of order 2q, adjoining ζ to L gives degree q. The field contains roots of both coprime orders, so its rational degree is at least the totient of their product. The minimal polynomial over L divides the cyclotomic polynomial of order 2q, giving the matching upper bound after the tower identity.

Euler's identity and ζ^q = −1 express the frequency at r as ζ^r − ζ^(q−r). Both exponents are nonzero. The lower exponents r and the upper exponents q−r are separately injective and their ranges are disjoint. In a vanishing linear combination, the coordinate at exponent zero is the coefficient of 1 and the coordinate at exponent r is the coefficient of the frequency at r. Independence of the first q root powers forces all these coefficients to vanish.

**Theorem 1.5 (Integer relations split).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \operatorname{Odd}\left(b\right) \Rightarrow \left(\forall c \in \operatorname{PositiveIndex}\left(2^{a}\right) \to \mathbb{Z},\; \forall d \in \operatorname{PathIndex}\left(b\right) \to \mathbb{Z},\; \sum_{r \in \operatorname{PositiveIndex}\left(2^{a}\right)} c_{r} \operatorname{theta}\left(2^{a}, r\right) + \sum_{j \in \operatorname{PathIndex}\left(b\right)} d_{j} \operatorname{beta}\left(b, j\right) = 0 \Leftrightarrow \left(\left(\forall r \in \operatorname{PositiveIndex}\left(2^{a}\right),\; c_{r} = 0\right) \land \sum_{j \in \operatorname{PathIndex}\left(b\right)} d_{j} \operatorname{beta}\left(b, j\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c and d be integer coefficients on the left positive mode labels and the right even-mode labels respectively. A right label j ranges from 1 to floor(b/2) and has the signed eigenvalue β_j = 2 cos(2πj/b). The root-pair formula puts each β_j in L. The entire right sum then acts as the coefficient of 1 in the independent left family. This includes conductor b = p² for every odd prime p.

For q = 8 and b = 9 the left labels are 1, 2 and 3. On the right, labels 1, 2 and 4 share folded residue 1 modulo 3, while label 3 has folded residue 0. The mixed integer relation lattice therefore consists exactly of c = 0 and d = (k, k, 0, k) for integers k. In particular the right mode at label 3 is −1 and the right mode at label 4 is strictly negative.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.PositiveIndex`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.cyclotomicSubfield`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.one_and_positive_frequencies_independent`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.positiveFrequency`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations](PrimePowerRelations.md)
