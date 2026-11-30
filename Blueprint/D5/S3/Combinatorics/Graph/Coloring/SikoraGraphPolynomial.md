# Graph polynomials and clique joins

## Abstract

The bounded coefficient test expresses Alon–Tarsi equality for the clique join.

**Theorem 1.1 (Complete multipartite coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.hasBoundedCoefficient_completeMultipartite_iff_collapsed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.hasBoundedCoefficient_completeMultipartite_iff_collapsed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

For positive part sizes, the rational graph polynomial of the complete multipartite graph has a nonzero coefficient at the chromatic cap exactly when the collapsed polynomial does.

**Theorem 1.2 (Success for the clique join).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.joinSuccess_iff_alonTarsiNumber_eq_of_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.joinSuccess_iff_alonTarsiNumber_eq_of_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

For a nonempty finite graph of chromatic number r, success at clique size k is equivalent to the joined graph having Alon–Tarsi number r + k. Success tests for a nonzero integer graph polynomial coefficient with each exponent at most r + k − 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.hasBoundedCoefficient_completeMultipartite_iff_collapsed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.joinSuccess_iff_alonTarsiNumber_eq_of_nonempty`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer](SikoraCollapseTransfer.md)
