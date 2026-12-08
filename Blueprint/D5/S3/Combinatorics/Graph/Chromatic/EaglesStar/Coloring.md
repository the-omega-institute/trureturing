# Labeled star colorings and power-sum coefficients

## Abstract

Labeled star homomorphism sums lift through ordinary monomials to unique rational power-sum coordinates.

**Theorem 1.1 (The finite labeling sum).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_at_target`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_at_target` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

The sum ranges over graph homomorphisms and all permutations of the star vertices. Its ordinary monomial coordinates lift to an alphabet of arbitrary cardinality, and specialization back to the target recovers the original sum.

**Theorem 1.2 (Rational power-sum expansion).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

For an N-vertex source, evaluating on an N-variable alphabet exhibits the coefficient of every degree-N partition, including the empty partition at N = 0.

**Theorem 1.3 (Uniqueness of the coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

The length-triangular change of basis has positive diagonal and determines the rational power-sum expansion uniquely.

**Theorem 1.4 (The nonbipartite case).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_zero_of_no_bipartition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_zero_of_no_bipartition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

A homomorphism to a star induces a two-coloring by the preimage of its center. Without a bipartition the labeling sum vanishes in every alphabet.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_at_target`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.chromatic_zero_of_no_bipartition`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_expansion`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.starPowerCoeff_unique`
