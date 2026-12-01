# The squarefree stationary denominators

## Abstract

The stationary probabilities on a squarefree residue ring have sharp rational and integral common denominators.

**Definition 1.1 (Chinese remainder coordinates).**

$$\forall m \in \mathbb{N},\; \operatorname{Squarefree}\left(m\right) \Rightarrow \operatorname{squarefreeCRT}\left(m\right) : \operatorname{ZMod}\left(m\right) \equiv \prod_{p \in \operatorname{primeFactors}\left(m\right)} \operatorname{ZMod}\left(p\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefreeCRT` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The index set is the set of prime factors of m. Each coordinate is the canonical reduction modulo its prime, and the equivalence preserves the ring operations. The index set is empty when m equals one.

**Theorem 1.2 (The support-moment balance equation).**

$$\forall m \in \mathbb{N},\; \operatorname{Squarefree}\left(m\right) \Rightarrow \left(\forall a \in \mathbb{R},\; \forall pi \in \operatorname{ZMod}\left(m\right) \to \mathbb{R},\; \forall S \in \operatorname{Finset}\left(\operatorname{primeFactors}\left(m\right)\right),\; \operatorname{Stationary}\left(a, pi\right) \Rightarrow \left(1 - \left(1 - a\right) \cdot \frac{\operatorname{u}\left(S\right)}{\operatorname{m}\left(S\right)}\right) \cdot \operatorname{supportMoment}\left(m, S, pi\right) = a \cdot \frac{\operatorname{u}\left(S\right)}{\operatorname{m}\left(S\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_support_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

For S a subset of the prime factors, m(S) is the product of the selected primes and u(S) the product of their predecessors. The moment is the mass of states nonzero at every selected Chinese remainder coordinate. The empty moment is one.

**Definition 1.3 (Polynomial clearing over a coefficient ring).**

$$\forall R \in Type,\; \forall A \in Type,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] [\operatorname{CommRing}\left(A\right)] \forall f \in \operatorname{RingHom}\left(A, \mathbb{R}\right),\; \forall D \in A[X],\; \operatorname{Clears}\left(R, A, f, D\right) \Leftrightarrow \left(\forall x \in R,\; \exists N \in A[X],\; \forall t \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \left(\left(0 < t \land t \le 1\right) \land \operatorname{Stationary}\left(t, pi\right)\right) \Rightarrow \operatorname{eval}\left(f, t, D\right) \cdot pi\left(x\right) = \operatorname{eval}\left(f, t, N\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.Clears` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

A clearer D has one polynomial numerator N for each state. Both are evaluated through the same coefficient map f, and the identity holds for every stationary vector throughout the parameter interval.

**Definition 1.4 (The monic linear-factor product).**

$$\forall m \in \mathbb{N},\; \operatorname{rationalDenominator}\left(m\right) = \prod_{S \in \operatorname{nonemptySubsets}\left(\operatorname{primeFactors}\left(m\right)\right)} (X - 1 + \frac{\operatorname{m}\left(S\right)}{\operatorname{u}\left(S\right)})$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.rationalDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The product contains every nonempty prime subset, including the full prime set when it is nonempty. The factor for S is X minus the root one minus m(S) divided by u(S).

**Definition 1.5 (The primitive factors with the full-set content).**

$$\forall m \in \mathbb{N},\; \operatorname{integralDenominator}\left(m\right) = \operatorname{gcd}\left(\operatorname{m}\left(\operatorname{primeFactors}\left(m\right)\right), \operatorname{u}\left(\operatorname{primeFactors}\left(m\right)\right)\right) \cdot \prod_{S \in \operatorname{nonemptySubsets}\left(\operatorname{primeFactors}\left(m\right)\right)} \operatorname{primitivePart}\left(\operatorname{L}\left(S\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.integralDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

Write L(S) for m(S) minus u(S) plus u(S) times X. Its content is the gcd of m(S) and u(S). Multiply the primitive factors for the nonempty subsets and scale the product by the content of the full prime set.

**Theorem 1.6 (Sharp rational and integral clearing).**

$$\forall m \in \mathbb{N},\; \operatorname{Squarefree}\left(m\right) \Rightarrow \left(\operatorname{Monic}\left(\operatorname{rationalDenominator}\left(m\right)\right) \land \left(\operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Q}, \operatorname{cast}\left(\mathbb{Q}\right), \operatorname{rationalDenominator}\left(m\right)\right) \land \left(\left(\forall D \in \mathbb{Q}[X],\; \operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Q}, \operatorname{cast}\left(\mathbb{Q}\right), D\right) \Rightarrow \operatorname{rationalDenominator}\left(m\right) \mid D\right) \land \left(0 < \operatorname{leadingCoeff}\left(\operatorname{integralDenominator}\left(m\right)\right) \land \left(\operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Z}, \operatorname{cast}\left(\mathbb{Z}\right), \operatorname{integralDenominator}\left(m\right)\right) \land \left(\forall D \in \mathbb{Z}[X],\; \operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Z}, \operatorname{cast}\left(\mathbb{Z}\right), D\right) \Rightarrow \operatorname{integralDenominator}\left(m\right) \mid D\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_denominators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

After common coordinates cancel, the largest prime in a symmetric difference distinguishes the ratios m(S) divided by u(S). Evaluating the cleared support-moment identity at its nonzero root forces each monic factor into any rational clearer. Descending through support classes recovers point probabilities from the moments, using the number of states in each class. Every content divides the full-set content, so the integral product clears these point probabilities. At the unit state the stationary probability is a divided by the full-set factor. Comparing coefficients forces its content into every integral clearer. Gauss's lemma supplies divisibility by the primitive product after taking out this content.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.Clears`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.integralDenominator`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.rationalDenominator`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefreeCRT`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_denominators`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_support_moment`
- Dependency: [D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator](StationaryDenominator.md)
