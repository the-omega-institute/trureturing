# The squarefree stationary denominators

## Abstract

The stationary probabilities on a squarefree residue ring have sharp rational and integral common denominators.

**Definition 1.1 (Chinese remainder coordinates).**

$$\forall m \in \mathbb{N},\; \forall hm \in \operatorname{Squarefree}\left(m\right),\; \operatorname{squarefreeCRT}\left(hm\right) : \operatorname{RingEquiv}\left(\operatorname{ZMod}\left(m\right), \prod_{p\in \left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}} \operatorname{ZMod}\left((p : \mathbb{N})\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefreeCRT` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

Each index is a subtype element of Nat.primeFactors m. The type RingEquiv is Lean’s ≃+* type. Each coordinate is the canonical reduction modulo its prime, and the equivalence preserves the ring operations. The index set is empty when m equals one.

**Theorem 1.2 (The support-moment balance equation).**

$$\forall m \in \mathbb{N},\; \forall hm \in \operatorname{Squarefree}\left(m\right),\; \forall a \in \mathbb{R},\; \forall pi \in \operatorname{ZMod}\left(m\right) \to \mathbb{R},\; (\text{letI} \operatorname{NeZero}\left(m\right) := \langle\operatorname{Squarefree.ne_{zero}}\left(hm\right)\rangle\quad\text{in} \operatorname{Stationary}\left(a, pi\right)) \Rightarrow \left(\forall S \in \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right),\; \text{letI} \operatorname{NeZero}\left(m\right) := \langle\operatorname{Squarefree.ne_{zero}}\left(hm\right)\rangle\quad\text{in} \text{let} c : \mathbb{R} := \frac{(\prod_{p\in S} ((p : \mathbb{N}) - 1 : \mathbb{N}) : \mathbb{R})}{(\prod_{p\in S} (p : \mathbb{N}) : \mathbb{R})}\quad\text{in} \text{let} mu : \mathbb{R} := \sum_{x\in \operatorname{ZMod}\left(m\right)} pi\left(x\right) \cdot (\text{if} \forall p\in S, \operatorname{squarefreeCRT}\left(hm\right)\left(x\right)\left(p\right) \ne 0 \text{then} 1 \text{else} 0)\quad\text{in} \left(1 - \left(1 - a\right) \cdot c\right) \cdot mu = a \cdot c\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_support_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The local NeZero m instance uses hm.ne_zero for the finite-ring sums and for Stationary. The selected primes and their natural predecessors are multiplied and cast to the reals. The moment is the mass of states nonzero at every selected Chinese remainder coordinate. The empty moment is one.

**Definition 1.3 (Polynomial clearing over a coefficient ring).**

$$\forall R \in Type*,\; \forall A \in Type*,\; [\operatorname{CommRing}\left(R\right)] [\operatorname{Fintype}\left(R\right)] [\operatorname{DecidableEq}\left(R\right)] [\operatorname{CommRing}\left(A\right)] \forall f \in \operatorname{RingHom}\left(A, \mathbb{R}\right),\; \forall D \in A[X],\; \operatorname{Clears}\left(R, A, f, D\right) \Leftrightarrow \left(\forall x \in R,\; \exists N \in A[X],\; \forall t \in \mathbb{R},\; \forall pi \in R \to \mathbb{R},\; \left(\left(0 < t \land t \le 1\right) \land \operatorname{Stationary}\left(t, pi\right)\right) \Rightarrow \operatorname{Polynomial.eval}_{2}\left(f, t, D\right) \cdot pi\left(x\right) = \operatorname{Polynomial.eval}_{2}\left(f, t, N\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.Clears` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

A clearer D has one polynomial numerator N for each state. Polynomial.eval₂ evaluates both through the same ring homomorphism f to the reals. For each state the numerator works for every stationary vector throughout the parameter interval.

**Definition 1.4 (The monic linear-factor product).**

$$\forall m \in \mathbb{N},\; \text{let} \operatorname{predecessorProduct}\left((S : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right) : \mathbb{N} := \prod_{p\in S} ((p : \mathbb{N}) - 1 : \mathbb{N})\quad\text{in} \text{let} \operatorname{primeProduct}\left((S : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right) : \mathbb{N} := \prod_{p\in S} (p : \mathbb{N})\quad\text{in} (\operatorname{rationalDenominator}\left(m\right) : \mathbb{Q}[X]) = \prod_{S\in \operatorname{Finset.erase}\left(\operatorname{Finset.powerset}\left((Finset.univ : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right), \emptyset\right)} (X - \operatorname{Polynomial.C}\left(1 - \frac{(\operatorname{primeProduct}\left(S\right) : \mathbb{Q})}{(\operatorname{predecessorProduct}\left(S\right) : \mathbb{Q})}\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.rationalDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The product contains every nonempty prime subset, including the full prime set when it is nonempty. The polynomial factor is X minus the constant polynomial at root S. The root is one minus primeProduct S divided by predecessorProduct S in the rationals.

**Definition 1.5 (The primitive factors with the full-set content).**

$$\forall m \in \mathbb{N},\; \text{let} \operatorname{predecessorProduct}\left((S : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right) : \mathbb{N} := \prod_{p\in S} ((p : \mathbb{N}) - 1 : \mathbb{N})\quad\text{in} \text{let} \operatorname{primeProduct}\left((S : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right) : \mathbb{N} := \prod_{p\in S} (p : \mathbb{N})\quad\text{in} \text{let} \operatorname{linear}\left((S : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right) : \mathbb{Z}[X] := \operatorname{Polynomial.C}\left((\operatorname{primeProduct}\left(S\right) : \mathbb{Z}) - (\operatorname{predecessorProduct}\left(S\right) : \mathbb{Z})\right) + \operatorname{Polynomial.C}\left((\operatorname{predecessorProduct}\left(S\right) : \mathbb{Z})\right) \cdot X\quad\text{in} \text{let} \operatorname{nonemptySubsets}\left(m\right) : \operatorname{Finset}\left(\operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right)\right) := \operatorname{Finset.erase}\left(\operatorname{Finset.powerset}\left((Finset.univ : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right), \emptyset\right)\quad\text{in} \text{let} \operatorname{topContent}\left(m\right) : \mathbb{Z} := \operatorname{Polynomial.content}\left(\operatorname{linear}\left((Finset.univ : \operatorname{Finset}\left(\left\{q : \mathbb{N} \mid q \in \operatorname{Nat.primeFactors}\left(m\right)\right\}\right))\right)\right)\quad\text{in} \text{let} \operatorname{primitiveProduct}\left(m\right) : \mathbb{Z}[X] := \prod_{S\in \operatorname{nonemptySubsets}\left(m\right)} \operatorname{Polynomial.primPart}\left(\operatorname{linear}\left(S\right)\right)\quad\text{in} (\operatorname{integralDenominator}\left(m\right) : \mathbb{Z}[X]) = \operatorname{Polynomial.C}\left(\operatorname{topContent}\left(m\right)\right) \cdot \operatorname{primitiveProduct}\left(m\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.integralDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

The polynomial linear S has integer coefficients. Its nonnegative content is the gcd of primeProduct S and predecessorProduct S. The integral denominator multiplies the primitive parts over the nonempty subsets by the constant polynomial at the full-set content.

**Theorem 1.6 (Sharp rational and integral clearing).**

$$\forall m \in \mathbb{N},\; \forall hm \in \operatorname{Squarefree}\left(m\right),\; \text{letI} \operatorname{NeZero}\left(m\right) := \langle\operatorname{Squarefree.ne_{zero}}\left(hm\right)\rangle\quad\text{in} \operatorname{Polynomial.Monic}\left(\operatorname{rationalDenominator}\left(m\right)\right) \land \left(\operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Q}, \operatorname{Rat.castHom}\left(\mathbb{R}\right), \operatorname{rationalDenominator}\left(m\right)\right) \land \left(\left(\forall D \in \mathbb{Q}[X],\; \operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Q}, \operatorname{Rat.castHom}\left(\mathbb{R}\right), D\right) \Rightarrow \operatorname{rationalDenominator}\left(m\right) \mid D\right) \land \left(0 < \operatorname{Polynomial.leadingCoeff}\left(\operatorname{integralDenominator}\left(m\right)\right) \land \left(\operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Z}, \operatorname{Int.castRingHom}\left(\mathbb{R}\right), \operatorname{integralDenominator}\left(m\right)\right) \land \left(\forall D \in \mathbb{Z}[X],\; \operatorname{Clears}\left(\operatorname{ZMod}\left(m\right), \mathbb{Z}, \operatorname{Int.castRingHom}\left(\mathbb{R}\right), D\right) \Rightarrow \operatorname{integralDenominator}\left(m\right) \mid D\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_denominators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer and Pooja Singla (2019). *Random motion on finite rings, I: commutative rings*. DOI: [10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w). URL: <https://arxiv.org/abs/1605.05089v4>.

*Commentary.*

After common coordinates cancel, the largest prime in a symmetric difference distinguishes the ratios m(S) divided by u(S). Evaluating the cleared support-moment identity at its nonzero root forces each monic factor into any rational clearer. Descending through support classes recovers point probabilities from the moments, using the number of states in each class. Every content divides the full-set content, so the integral product clears these point probabilities. At the state 1 the stationary probability is a divided by the full-set factor. Comparing coefficients forces its content into every integral clearer. Gauss's lemma supplies divisibility by the primitive product after taking out this content. With the subset sign in the printed product read inclusively, the printed linear-factor product and the monic rational denominator are associates in the rational polynomial ring. The positive-leading integral denominator uses one full-set content multiplier. At modulus 30 the printed product is four times the minimal integral product. At modulus one both normalized denominators are one.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.Clears`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.integralDenominator`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.rationalDenominator`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefreeCRT`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_denominators`
- Truth anchor: `D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.squarefree_support_moment`
- Dependency: [D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator](StationaryDenominator.md)
