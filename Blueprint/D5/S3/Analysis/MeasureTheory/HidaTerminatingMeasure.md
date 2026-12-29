# Lebesgue measure of the terminating positions in additive Euclid

## Abstract

The terminating starts with at least one irrational coordinate form a Lebesgue null set.

**Definition 1.1 (The grouped step).**

$$\forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; \operatorname{T}\left((x, y)\right) = \operatorname{if}\left(y = 0, (x, y), (y, x + \operatorname{ceil}\left(\frac{1 - x}{y}\right) \cdot y - 1)\right)$$

*Formalization.* `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.groupedStep` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Hida's real game starts at a pair with 0 ≤ y ≤ x < 1 and uses remainders modulo one. For y > 0, let a be the integer ceiling of (1 − x)/y. After unwrapped moves with total multiplier s < a, the position is (x + sy, y). The next legal multiplier ranges from 1 to a − s. A smaller choice increases s and leaves the new first coordinate below 1. The choice a − s brings the cumulative multiplier to a. Reduction modulo one then subtracts exactly one, since 0 ≤ x + ay − 1 < y < 1. Sorting gives (y, x + ay − 1).

Every play that continues while a move is available therefore reaches that grouped position within a moves. If the grouped orbit reaches the terminal edge, all plays terminate. If it never reaches the edge, choosing the wrapping move at every turn gives an infinite legal play. The argument is the grouped recurrence in the proof of Theorem 3, pp. 14–15. The displayed Lean function extends this rule to all real pairs and fixes every pair with y = 0.

**Definition 1.2 (The set in the measure question).**

$$A = \{(x, y) \mid ((0 \le y) \land ((y \le x) \land (x < 1))) \land (\exists n \in \mathbb{N},\; (\left(T^{(n)}\right)\left((x, y)\right))_{2} = 0)\} \setminus \mathbb{Q}^{2}$$

*Formalization.* `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.irrationalTerminatingPositions` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Here T denotes groupedStep, and its parenthesized exponent counts iterations. Lean defines E by finite arrival at the terminal edge from positionDomain. The grouped recurrence identifies this set with Hida's all-play termination set. The index includes zero, so E contains initially terminal points. The set A removes the image of the rational plane in the real plane, excluding exactly pairs with both coordinates rational. In particular, terminal points (x, 0) with irrational x in the initial domain remain.

**Definition 1.3 (Hida's measure question).**

$$claim = \left((\operatorname{NullMeasurableSet}\left(A, \mu\right)) \land (0 < \left(\mu_{c}\right)\left(A\right))\right)$$

*Formalization.* `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.claim` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Section 4, p. 19 asks, “Is the set $E\setminus\mathbb{Q}^{2}$ measurable and of positive measure?” Here μ is the product of the Borel Lebesgue measures on the real line, and μc is its completion. Null measurability for μ is precisely measurability in that completion.

**Theorem 1.4 (Measurable with measure zero).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result` (`✓ std3`). ∎

*Resolves.* `Problems/hida-2026-additive-euclid-terminating-measure` (refuted) by `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hida-2026-additive-euclid-terminating-measure","declaration_gid":"D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Each orbit that reaches the terminal edge supplies a finite word of positive ceiling digits up to the first position with second coordinate zero. The empty word has second-coordinate coefficients (0, 1, 0). Prepending k changes (u, v, c) to (v, u + kv, c − v), preserving u ≥ 0 and v > 0. The resulting second coordinate is ux + vy + c. Each terminating start therefore lies on the zero set of its word's affine function.

There are countably many finite words. Each corresponding line is closed. Since v > 0, each vertical section consists of the single point y = −(ux + c)/v and has one-dimensional measure zero. The product measure of each line is zero, so their countable union is a null cover of E. Its subset A is therefore Lebesgue measurable with measure zero, giving $(\operatorname{NullMeasurableSet}\left(A, \mu\right)) \land (\left(\mu_{c}\right)\left(A\right) = 0)$. The nullity refutes the positive-measure conjunct of the question.

## References

- Truth anchor: `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.claim`
- Truth anchor: `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.groupedStep`
- Truth anchor: `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.irrationalTerminatingPositions`
- Truth anchor: `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result`
