# Local power-graph counts and the parameter formula

## Abstract

The local ordinary power-graph counts by order and height determine the parameter formula.

**Definition 1.1 (Primary factor).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Primary`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Primary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The rank-two additive group of residues in the two p-power coordinates.

**Definition 1.2 (The group of the problem).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Group`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Group` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The rank-two primary factor times the cyclic group of order qᵃ.

**Definition 1.3 (Local ordinary power-graph count).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight` (`✓ std3`).

*Citation.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

At a nonzero displacement the endpoints are distinct. Their cyclic subgroups must be comparable by inclusion.

**Definition 1.4 (Admissible connection sets).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.admissible`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.admissible` (`✓ std3`).

*Citation.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

A connection set omits zero, is closed under negation and generates the group.

**Definition 1.5 (Density of a connection set).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.density`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.density` (`✓ std3`).

*Citation.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Divide the total weight by the group order times the cardinality of the set. Each shared undirected edge is counted twice in the weight sum, including at involutions.

**Definition 1.6 (Connected intersection density).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.connectedDensity`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.connectedDensity` (`✓ std3`).

*Citation.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Definition 1.4 takes the maximum density over all admissible connection sets.

**Definition 1.7 (Height and order cutoffs).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.killedAtHeight`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.killedAtHeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

E counts the elements of pʰP killed by pʳ. The exponents in the two coordinates are min(r, u − h) and min(r, v − h) with natural subtraction.

**Definition 1.8 (Exact primary layer size).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.multiplicity`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.multiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The two differences of E impose exact order pʳ. Subtracting the result at height h + 1 imposes exact height h.

**Definition 1.9 (Primary weight).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primaryWeight`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primaryWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Add the pʳ vertices in the cyclic subgroup to the proper cyclic overgroups counted through multiplication by pʲ for 1 ≤ j ≤ h.

**Definition 1.10 (Cyclic layer size).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicMultiplicity`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The identity has order one. At positive exponent b the count is (q − 1) times q raised to b − 1.

**Definition 1.11 (Strict cyclic inclusion count).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicStrict`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicStrict` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

For an identity displacement the count is zero. Otherwise each strict direction contributes q raised to b − 1.

**Definition 1.12 (Product weight).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layerWeight`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layerWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The product of the two local counts loses two opposite-direction products, each p raised to r − 1 times the strict cyclic count.

**Definition 1.13 (Group size).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.groupSize`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.groupSize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

N is the product of the orders of the three cyclic factors.

**Definition 1.14 (Maximum primitive weight).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primitiveBound`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primitiveBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

W is the product of pᵛ and qᵃ.

**Definition 1.15 (Parameter type).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Layer`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Layer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

A triple consists of a primary order exponent, a primary height and a cyclic order exponent.

**Definition 1.16 (Parameter layers).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layers`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The primary exponents run from 1 through v, positive heights from 1 through v − 1, and cyclic exponents from 0 through a. Each included primary layer has positive multiplicity.

**Definition 1.17 (Parameter thresholds).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholds`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholds` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Take N together with attained layer weights strictly above W.

**Definition 1.18 (Primitive generator patterns).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.generatorPatterns`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.generatorPatterns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The pair (4, 4W) is always available. The pair (3, 2W + 2qᵃ) is also available when p = 2 and u = 1.

**Definition 1.19 (Counts and weights at a threshold).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholdTotals`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholdTotals` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

M counts the nonzero pure cyclic factor and every retained layer of weight at least t. Z adds their weights, using N on the pure cyclic factor.

**Definition 1.20 (Finite parameter index set).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidateIndices`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidateIndices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Take the product of the threshold set and the primitive generator patterns.

**Definition 1.21 (Density of a candidate).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidate`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

For pattern (k, β) and threshold t the numerator is Z(t) + β and the denominator is N(M(t) + k).

**Definition 1.22 (Parameter density).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.closedDensity`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.closedDensity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Take the maximum candidate over the finite parameter index set.

**Definition 1.23 (Multiples of a prime power).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible`

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The image of multiplication by pʰ is the subgroup of elements of height at least h.

**Theorem 1.24 (Nested prime power images).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible_antitone`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Increasing the exponent gives a smaller subgroup.

**Theorem 1.25 (Primary exponent).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primary_killed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primary_killed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The second coordinate exponent dominates the first, so pᵛ kills the product.

**Theorem 1.26 (Cyclic exponent).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclic_killed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclic_killed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The order of the finite cyclic group kills every element.

**Theorem 1.27 (Exact order and height cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_order_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_order_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Count the kernel of multiplication by pʳ inside the divisible subgroup in each cyclic coordinate. The product and two nested differences give the exact layer size.

**Theorem 1.28 (Exact cyclic order cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_cyclic_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_cyclic_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The number of elements of given order in a cyclic group is the totient of that order.

**Theorem 1.29 (Weight of a pure cyclic displacement).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_pure_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_pure_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The primary cyclic subgroup stays fixed and the cyclic factor has comparable subgroups at every vertex.

**Theorem 1.30 (Exact ordinary power-graph count).**

Lean statement: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_layer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Coprime cyclic subgroups split in the product. From the product of the coordinate-local sets remove the disjoint cases in which one coordinate is strictly increasing and the other strictly decreasing.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Group`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Layer`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.Primary`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.admissible`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.candidateIndices`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_cyclic_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.card_order_height`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.closedDensity`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.connectedDensity`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicMultiplicity`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclicStrict`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.cyclic_killed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.density`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.divisible_antitone`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.generatorPatterns`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.groupSize`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.killedAtHeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layerWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.layers`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.multiplicity`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primaryWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primary_killed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.primitiveBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholdTotals`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.thresholds`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_layer`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.weight_pure_cyclic`
