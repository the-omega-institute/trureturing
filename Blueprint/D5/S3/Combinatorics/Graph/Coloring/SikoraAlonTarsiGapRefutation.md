# Sikora's Question 9.2

## Abstract

The clipped collapse has unbounded error at chromatic number two.

**Definition 1.1 (A uniform gap bound at chromatic number two).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.claim` (`✓ std3`).

*Citation.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

There is a single natural number B such that, for every finite simple graph of chromatic number two, the absolute value of f minus the maximum of (AT(M) minus two) over all optimal two-colourings is at most B. For each colouring, M is its clipped collapse and AT(M) is the Alon–Tarsi number of that collapse.

Every edge is represented by one oriented pair. Its factor is the difference of the two vertex variables. The join polynomial adds one factor for each edge from an original vertex to a clique vertex and one for each edge of the clique.

An Alon–Tarsi number is the least threshold d for which the polynomial has a nonzero coefficient with every exponent less than d. The join threshold f is attained at the least k for which the joined graph has Alon–Tarsi number 2 + k. Theorem 1.1 gives existence of f. Surjective proper colourings by two labels give exactly the partitions under consideration, up to exchanging labels. The sole collapse multiplicity is the cross-edge count minus the sum of the class sizes plus two, clipped below at one.

**Theorem 1.2 (A family with zero collapse gap and unbounded join threshold).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/sikora-2026-alon-tarsi-gap` (refuted) by `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sikora-2026-alon-tarsi-gap","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

No single natural number B bounds the absolute value of f minus the maximum of (AT(M) minus two) over all optimal two-colourings for every finite simple graph of chromatic number two.

Given a bound B, put m = 2B + 4. Take the complete bipartite graph with two parts of size m and add m² isolated vertices. Its edges force both colours, and the two parts give a proper colouring. Every two-colouring puts all m² edges across classes whose sizes sum to 2m + m². The clipped multiplicity is therefore one, and the collapse has Alon–Tarsi number two.

For k ≤ B, the polynomial of the complete bipartite core joined with the k-clique is homogeneous of degree m² + 2mk + binom(k, 2). That exceeds (2m + k)(k + 1), the greatest total degree with every exponent at most k + 1 on the core and clique. Relabelling embeds its variables in the full join. The remaining factors join isolated vertices to the clique. In a product coefficient, each contributing exponent vector is a sum of nonnegative vectors. A bounded vector in the full join would therefore require a bounded vector from the core factor. The attained least successful k lies above B.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result`
