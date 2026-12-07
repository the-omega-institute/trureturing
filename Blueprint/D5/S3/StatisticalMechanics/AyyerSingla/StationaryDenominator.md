# The finite-ring stationary denominator

## Abstract

Stationarity and rational linear factorization for the finite-ring addition and multiplication chain.

**Definition 1.1 (Transition probabilities).**

$$\forall R \in Type*,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \forall a \in \mathbb{R},\; \forall y \in R,\; \forall x \in R,\; \operatorname{transition}\left(a, y, x\right) = \frac{a \cdot (\operatorname{Finset.card}\left(\operatorname{Finset.filter}\left((\lambda t : R, y + t = x), Finset.univ\right)\right) : \mathbb{R})}{(\operatorname{Fintype.card}\left(R\right) : \mathbb{R})} + \frac{\left(1 - a\right) \cdot (\operatorname{Finset.card}\left(\operatorname{Finset.filter}\left((\lambda t : R, y \cdot t = x), Finset.univ\right)\right) : \mathbb{R})}{(\operatorname{Fintype.card}\left(R\right) : \mathbb{R})}$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.transition` (`✓ std3`).

*Citation.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The chain adds a uniform ring element with probability a and multiplies by a uniform ring element with probability one minus a. Each filtered finset contains the choices reaching x from y. Both fiber cardinalities and the ring cardinality are cast to the reals before division.

**Definition 1.2 (Stationary probability vector).**

$$\forall R \in Type*,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \forall a \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \operatorname{Stationary}\left(a, pi\right) \Leftrightarrow \left(\left(\forall x \in R,\; 0 \le pi\left(x\right)\right) \land \left(\sum_{x\in R} pi\left(x\right) = 1 \land \left(\forall x \in R,\; pi\left(x\right) = \sum_{y\in R} pi\left(y\right) \cdot \operatorname{transition}\left(a, y, x\right)\right)\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.Stationary` (`✓ std3`).

*Citation.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The vector is nonnegative, has total mass one, and satisfies the one-step balance equation in each state.

**Theorem 1.3 (The reduced common denominator splits over the rationals).**

$$\forall R \in Type*,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] \exists D \in \mathbb{Q}[X],\; \exists N \in R \to \mathbb{Q}[X],\; \left(\forall a \in \mathbb{R},\; 0 < a \Rightarrow 0 < \operatorname{Polynomial.eval}_{2}\left(\operatorname{Rat.castHom}\left(\mathbb{R}\right), a, D\right)\right) \land \left(\left(\forall a \in \mathbb{R},\; \left(0 < a \land a \le 1\right) \Rightarrow \exists! pi: R \to \mathbb{R}, \operatorname{Stationary}\left(a, pi\right)\right) \land \left(\left(\forall a \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \left(\left(0 < a \land a \le 1\right) \land \operatorname{Stationary}\left(a, pi\right)\right) \Rightarrow \left(\forall x \in R,\; pi\left(x\right) = \frac{\operatorname{Polynomial.eval}_{2}\left(\operatorname{Rat.castHom}\left(\mathbb{R}\right), a, N\left(x\right)\right)}{\operatorname{Polynomial.eval}_{2}\left(\operatorname{Rat.castHom}\left(\mathbb{R}\right), a, D\right)}\right)\right) \land \operatorname{Polynomial.Splits}\left(\operatorname{Finset.lcm}\left((Finset.univ : \operatorname{Finset}\left(R\right)), (\lambda x : R, \operatorname{RatFunc.denom}\left(\frac{\operatorname{algebraMap}\left(\mathbb{Q}[X], \operatorname{RatFunc}\left(\mathbb{Q}\right), N\left(x\right)\right)}{\operatorname{algebraMap}\left(\mathbb{Q}[X], \operatorname{RatFunc}\left(\mathbb{Q}\right), D\right)}\right))\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result` (`✓ std3`). ∎

*Resolves.* `Problems/ayyer-singla-2019-stationary-denominator-factorization` (proved) by `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ayyer-singla-2019-stationary-denominator-factorization","declaration_gid":"D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

Multiplication from y gives a uniform sample from yR because all nonempty additive fibers have the same size. Stationarity is constant on the generators of a principal ideal I. Grouping the balance equation by ideals gives the diagonal factor card(I) minus the number of generators plus that number times a. Strictly larger ideals supply the remaining terms. Descending induction clears them with one common product, whose factors are positive for a greater than zero. The same recursion gives a nonnegative vector, and summing the balance equations yields total mass one. Every reduced denominator divides the common product, as does their least common multiple. This proves the qualitative factorization asked for in Section 7 over the rationals. Polynomial.eval₂ uses the rational-to-real coefficient map for evaluation, and RatFunc.denom takes the reduced denominator in the rational function field.

**Theorem 1.4 (Support moments of prime-field products).**

$$\forall I \in Type*,\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall p \in I \to \mathbb{N},\; [\forall i \in I,\; \operatorname{Fact}\left(\operatorname{Nat.Prime}\left(p\left(i\right)\right)\right)] [\forall i \in I,\; \operatorname{NeZero}\left(p\left(i\right)\right)] \forall a \in \mathbb{R},\; \forall pi \in (\prod_{i\in I} \operatorname{ZMod}\left(p\left(i\right)\right)) \to \mathbb{R},\; \operatorname{Stationary}\left(a, pi\right) \Rightarrow \left(\forall S \in \operatorname{Finset}\left(I\right),\; \text{let} c : \mathbb{R} := \frac{(\prod_{i\in S} (p\left(i\right) - 1 : \mathbb{N}) : \mathbb{R})}{(\prod_{i\in S} p\left(i\right) : \mathbb{R})}\quad\text{in} \text{let} mu : \mathbb{R} := \sum_{x\in (\prod_{i\in I} \operatorname{ZMod}\left(p\left(i\right)\right))} pi\left(x\right) \cdot (\text{if} \forall i\in S, x\left(i\right) \ne 0 \text{then} 1 \text{else} 0)\quad\text{in} \left(1 - \left(1 - a\right) \cdot c\right) \cdot mu = a \cdot c\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.product_support_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The state space is the dependent product of residue fields, with a prime fact and a nonzero-modulus instance for each coordinate. The moment is the mass of states nonzero at every coordinate in S. After multiplication the event is the intersection of the corresponding events for the initial state and the uniform multiplier. Its uniform probability is the product of the nonzero fractions on the selected coordinates.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.Stationary`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.product_support_moment`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.result`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.transition`
