# Caro, Petruševski, Škrekovski and Tuza’s Conjecture 28

## Abstract

The odd-independence density of integer grids tends to one half.

**Definition 1.1 (Odd-independence density in the full integer grid).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.oddGridDensity`

*Formalization.* `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.oddGridDensity` (`✓ std3`).

*Citation.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

For dimension d the vertices are the integer d-tuples. An edge changes one coordinate by +1 or −1. A set S is admissible if it is independent and each vertex outside S has finitely many neighbors in S, with count zero or odd.

For each side length n and each lower corner a in the integer lattice, count S in the box of points x satisfying aᵢ ≤ xᵢ < aᵢ + n in all d coordinates and divide by nᵈ. Take the supremum over every a at each n and then the limsup as n tends to infinity. The grid density ρ(d) is the supremum of these upper densities over all admissible S.

**Definition 1.2 (The published limit assertion).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.claim`

*Formalization.* `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.claim` (`✓ std3`).

*Citation.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

As d tends to infinity through positive integers, the odd-independence density ρ(d) of the d-dimensional infinite grid tends to 1/3.

**Theorem 1.3 (Quantitative lower and upper bounds).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.density_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.density_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

For every positive integer d, let q be the largest power of two not exceeding 2d. Then 1/2 − 1/(2q) ≤ ρ(d) ≤ (2d − 1)/(4d − 1).

Reduce each integer coordinate modulo four and apply the cyclic Gray order 00, 01, 11, 10. The two moves in each coordinate toggle the two distinct bits of that block. Hence the map gives a bijection on each open neighborhood. Pull back the syndrome set of the binary 2d-cube. Each translated side-four box contains one preimage of every cube word. Boxes of side 4m tile into mᵈ such boxes. For every corner, sandwich a side-n box between boxes of sides 4⌊n/4⌋ and 4(⌊n/4⌋ + 1). Both ratios to n tend to one, so the fractions converge uniformly in the corner to the cube fraction.

Count edges from the k selected vertices of a translated side-n box into the box enlarged by one step on every face. All 2dk incidences end at unselected vertices. Each recipient has at most 2d − 1 selected neighbors, and there are at most (n + 2)ᵈ − k recipients. After dividing by nᵈ, the boundary factor (1 + 2/n)ᵈ tends to one for each fixed d. The bound holds uniformly in the corner.

**Theorem 1.4 (The limit is one half).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.corrected_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.corrected_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

As d tends to infinity through positive integers, ρ(d) tends to 1/2. The largest eligible power of two q exceeds d. Independently, adjacent pairing in one coordinate bounds the size of an independent set in every even-sided box by half its volume. Enlarging odd sides by one gives the same upper-density bound. The resulting lower bound 1/2 − 1/(2d) and upper bound 1/2 squeeze the sequence.

**Theorem 1.5 (Conjecture 28 is false).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result` (`✓ std3`). ∎

*Resolves.* `Problems/caro-petrusevski-skrekovski-tuza-grid-conjecture-28` (refuted) by `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"caro-petrusevski-skrekovski-tuza-grid-conjecture-28","declaration_gid":"D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

The odd-independence density of the d-dimensional integer grid does not tend to 1/3 through the positive dimensions. A real sequence has at most one limit, and 1/2 differs from 1/3.

## References

- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.claim`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.corrected_limit`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.density_bounds`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.oddGridDensity`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result`
- Dependency: [D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome](OddCubeSyndrome.md)
