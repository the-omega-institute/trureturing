# Svinin's Section 6 gcd conjecture

## Abstract

Forward coupled recurrences and gcd in Svinin's integer example.

**Definition 1.1 (The source equations).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.IsSourcePair`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.IsSourcePair` (`✓ std3`).

*Citation.* Andrei K. Svinin (2026). *On a certain system of discrete equations with the Laurent property*. URL: <https://arxiv.org/abs/2611.02309v1>.

*Commentary.*

Both sequences are positive rationals at every natural index. Their initial triples are (1, 1, 2) and (1, 1, 3). Equation (0.2) reads x(n)y(n+3) = 4x(n+1)y(n+2) + 2x(n+2)y(n+1) and y(n)x(n+3) = 4y(n+1)x(n+2) + y(n+2)x(n+1).

**Definition 1.2 (The gcd of the reduced numerators).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.g`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.g` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the natural gcd of the absolute values of the reduced numerators. For integer-valued arguments this is the ordinary integer gcd.

**Definition 1.3 (The forward gcd assertion).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.claim`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.claim` (`✓ std3`).

*Citation.* Andrei K. Svinin (2026). *On a certain system of discrete equations with the Laurent property*. URL: <https://arxiv.org/abs/2611.02309v1>.

*Commentary.*

The statement asserts a positive source pair exists and makes the integrality and gcd claims for every such pair at all natural indices, including zero.

**Theorem 1.4 (Integrality and nondecreasing gcd exponents).**

$$\left(\exists x \in \mathbb{N}\to\mathbb{Q},\; \exists y \in \mathbb{N}\to\mathbb{Q},\; \operatorname{IsSourcePair}\left(x, y\right)\right) \land \left(\forall x \in \mathbb{N}\to\mathbb{Q},\; \forall y \in \mathbb{N}\to\mathbb{Q},\; \operatorname{IsSourcePair}\left(x, y\right) \Rightarrow \left(\left(\forall n \in \mathbb{N},\; \operatorname{den}\left(\operatorname{x}\left(n\right)\right) = 1 \land \operatorname{den}\left(\operatorname{y}\left(n\right)\right) = 1\right) \land \left(\exists e \in \mathbb{N}\to\mathbb{N},\; \left(\forall n \in \mathbb{N},\; \operatorname{g}\left(x, y, n\right) = 2^{\operatorname{e}\left(n\right)}\right) \land \left(\forall n \in \mathbb{N},\; \operatorname{e}\left(n\right) \le \operatorname{e}\left(n + 1\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result` (`✓ std3`). ∎

*Resolves.* `Problems/svinin-2026-forward-gcd` (proved) by `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"svinin-2026-forward-gcd","declaration_gid":"D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2026). *On a certain system of discrete equations with the Laurent property*. URL: <https://arxiv.org/abs/2611.02309v1>.

*Commentary.*

Division by positive terms constructs the forward rational pair. The ratio v(n) = x(n)y(n+1)/(y(n)x(n+1)) preserves the first integral 39/2. The scalar Somos-5 recurrence with coefficients 14 and 87 gives the two integral terms at index 5 from their initial quintuples.

The five-step rational formulas exchange the residue classes (1, 3) and (3, 1) for (v(n), 2v(n+1)) modulo 8. The resulting ten-periodic valuation recurrence gives quadratic formulas for the two term valuations. Both are nonnegative. Their pointwise minimum is nondecreasing.

Over an integral prefix the coupled equations exclude common zeros modulo every odd prime other than 7 and exclude adjacent zeros in either component. Earlier equations supply a multiplier coprime to the prime when the next update would divide by a nonunit. Modulo 7 both updates and both unit conditions hold at all 36 cyclic indices, including the wraparound windows. The initial triples and division by units identify the integral prefix with this cycle. These facts and the nonnegative 2-adic valuations extend integrality by induction. They also give the gcd's prime support.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.IsSourcePair`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.claim`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.g`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result`
- Dependency: [D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart](LaurentSystemResidueChart.md)
