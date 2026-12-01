# The finite-ring stationary denominator

## Abstract

Stationarity and rational linear factorization for the finite-ring addition and multiplication chain.

**Definition 1.1 (Transition probabilities).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \forall a \in \mathbb{R},\; \forall y \in R,\; \forall x \in R,\; \operatorname{transition}\left(a, y, x\right) = \frac{a \cdot \operatorname{count}\left(\operatorname{addFiber}\left(R, y, x\right)\right) + \left(1 - a\right) \cdot \operatorname{count}\left(\operatorname{mulFiber}\left(R, y, x\right)\right)}{\operatorname{card}\left(R\right)}$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.transition` (`✓ std3`).

*Citation.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The chain adds a uniform ring element with probability a and multiplies by a uniform ring element with probability one minus a. The two counts enumerate the respective choices reaching x from y.

**Definition 1.2 (Stationary probability vector).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \forall a \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \operatorname{Stationary}\left(a, pi\right) \Leftrightarrow \left(\left(\forall x \in R,\; 0 \le pi\left(x\right)\right) \land \left(\sum_{x\in R} pi\left(x\right) = 1 \land \left(\forall x \in R,\; pi\left(x\right) = \sum_{y\in R} pi\left(y\right) \cdot \operatorname{transition}\left(a, y, x\right)\right)\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.Stationary` (`✓ std3`).

*Citation.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The vector is nonnegative, has total mass one, and satisfies the one-step balance equation in each state.

**Theorem 1.3 (The reduced common denominator splits over the rationals).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \exists D \in \mathbb{Q}[X],\; \exists N \in R \to \mathbb{Q}[X],\; \left(\forall a \in \mathbb{R},\; 0 < a \Rightarrow 0 < \operatorname{eval}\left(a, D\right)\right) \land \left(\left(\forall a \in \mathbb{R},\; \left(0 < a \land a \le 1\right) \Rightarrow \exists ! pi: R \to \mathbb{R}, \operatorname{Stationary}\left(a, pi\right)\right) \land \left(\left(\forall a \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \left(\left(0 < a \land a \le 1\right) \land \operatorname{Stationary}\left(a, pi\right)\right) \Rightarrow \left(\forall x \in R,\; pi\left(x\right) = \frac{\operatorname{eval}\left(a, N\left(x\right)\right)}{\operatorname{eval}\left(a, D\right)}\right)\right) \land \operatorname{Splits}\left(\operatorname{lcm}_{x\in R} \operatorname{denom}\left(\frac{\operatorname{embed}\left(N\left(x\right)\right)}{\operatorname{embed}\left(D\right)}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

Multiplication from y gives a uniform sample from yR because all nonempty additive fibers have the same size. Stationarity is constant on the generators of a principal ideal I. Grouping the balance equation by ideals gives the diagonal factor card(I) minus the number of generators plus that number times a. Strictly larger ideals supply the remaining terms. Descending induction clears them with one common product, whose factors are positive for a greater than zero. The same recursion gives a nonnegative vector, and summing the balance equations yields total mass one. Every reduced denominator divides the common product, as does their least common multiple.

**Theorem 1.4 (Support moments of prime-field products).**

$$\forall K \in Type,\; [\operatorname{Fintype}\left(K\right)] [\operatorname{DecidableEq}\left(K\right)] \forall p \in K \to \mathbb{N},\; \operatorname{primeCoordinates}\left(p\right) \Rightarrow \left(\forall a \in \mathbb{R},\; \forall pi \in \operatorname{productRing}\left(p\right) \to \mathbb{R},\; \forall S \in \operatorname{Finset}\left(K\right),\; \operatorname{Stationary}\left(a, pi\right) \Rightarrow \left(1 - \left(1 - a\right) \cdot \operatorname{uniformMoment}\left(p, S\right)\right) \cdot \operatorname{supportMoment}\left(p, S, pi\right) = a \cdot \operatorname{uniformMoment}\left(p, S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.product_support_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The moment is the mass of states nonzero at every coordinate in S. After multiplication the event is the intersection of the corresponding events for the initial state and the uniform multiplier. Its uniform probability is the product of the nonzero fractions on the selected coordinates.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.Stationary`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.product_support_moment`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.transition`
