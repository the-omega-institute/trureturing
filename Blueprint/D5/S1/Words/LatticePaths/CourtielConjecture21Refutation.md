# Courtiel–Melczer–Mishna–Raschel’s Conjecture 21

## Abstract

The coefficientwise converse for weighted lattice walks in the nonnegative orthant.

**Definition 1.1 (The origin-walk coefficient).**

Lean statement: `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.coefficient`

*Formalization.* `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.coefficient` (`✓ std3`).

*Citation.* Julien Courtiel, Stephen Melczer, Marni Mishna, Kilian Raschel (2017). *Weighted Lattice Walks and Universality Classes*. DOI: [10.1016/j.jcta.2017.06.008](https://doi.org/10.1016/j.jcta.2017.06.008). URL: <https://arxiv.org/abs/1609.05839v2>.

*Commentary.*

For a finite set of integer steps, each length-n word is indexed by a function from Fin n to the step set. The coefficient at a nonnegative endpoint exponent and time degree n sums the products of the step weights over those words whose vertices all lie in the orthant and whose endpoint has that exponent. This implements equations (34) and (35), with unit step weights for the unweighted series.

**Definition 1.2 (The published implication).**

Lean statement: `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.claim`

*Formalization.* `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.claim` (`✓ std3`).

*Citation.* Julien Courtiel, Stephen Melczer, Marni Mishna, Kilian Raschel (2017). *Weighted Lattice Walks and Universality Classes*. DOI: [10.1016/j.jcta.2017.06.008](https://doi.org/10.1016/j.jcta.2017.06.008). URL: <https://arxiv.org/abs/1609.05839v2>.

*Commentary.*

Conjecture 21 in section 5.6.1 quantifies over finite step sets in arbitrary dimension and strictly positive step weights. For real scaling constants α₁, …, α_d and β satisfying equation (36), it asserts both centrality and the exponential formula on every step with those same constants.

Equation (36) is imposed for every nonnegative endpoint exponent and every natural time degree, including degree zero and endpoints unreachable from the origin. The unweighted coefficient is multiplied by the product of the coordinate scales raised to the endpoint exponents and by β raised to the time degree. Definition 12 compares legal words of equal length with a common arbitrary start and equal endpoints. The step formula assigns weight β times the product of the coordinate scales raised to the signed integer coordinates of each step.

**Theorem 1.3 (Refutation by two interior loops).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/courtiel-2017-conjecture-21-weighted-lattice-walks` (refuted) by `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"courtiel-2017-conjecture-21-weighted-lattice-walks","declaration_gid":"D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Julien Courtiel, Stephen Melczer, Marni Mishna, Kilian Raschel (2017). *Weighted Lattice Walks and Universality Classes*. DOI: [10.1016/j.jcta.2017.06.008](https://doi.org/10.1016/j.jcta.2017.06.008). URL: <https://arxiv.org/abs/1609.05839v2>.

*Commentary.*

Take e = (1,0,0), a = (0,−1,2), b = (0,2,−1), and c = (0,−1,−1). The steps are e, −e, a, b, c. The weight of a is two and each other weight is one.

From the nonnegative x-axis each of a, b and c produces a negative coordinate. Induction on a legal word from the origin keeps every vertex on the axis and gives total weight one. Termwise equality of the finite sums at each index gives the series identity with all scales one.

From (1,2,2), the words abcabc and eee(−e)(−e)(−e) are legal length-six loops. The first has weight four and the second has weight one, so the centrality conjunct fails. The all-step formula with the exhibited unit scales would also assign weight one to a.

## References

- Truth anchor: `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.claim`
- Truth anchor: `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.coefficient`
- Truth anchor: `D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result`
