# Residual runs for six positive parts

## Abstract

Maximal fifth-cut runs and the endpoint condition for the six-part statistic.

**Definition 1.1 (Maximal runs of complementary cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix the first four weak cuts and vary the fifth. A remaining cut begins a run if its predecessor in that row is unavailable. The run ends immediately before the first subsequent unavailable position, including the sentinel beyond the rectangle. The first cut labels the run in lexicographic order. Each available cut corresponds uniquely to its label and rank, and the run contains one cut at every rank from its inclusive start up to its exclusive end.

**Theorem 1.2 (Integral divisibility of the residual census).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.residual_divisibility`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.residual_divisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For total n at least nine with gcd(n,6)=3, the exact residual census is divisible by the six-term geometric sum over the integers. The Gaussian hook identity gives a product identity whose even factors cancel. The correction contributes the factor 1+q³. Reducing the remaining geometric sums modulo 1+q+q² supplies the second factor. The reduced denominator is coprime to the divisor over the rationals, and monic division transfers divisibility to the integers.

**Theorem 1.3 (Quotient coefficients count endpoint differences).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.quotient_coeff_eq_endpoint_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.quotient_coeff_eq_endpoint_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the complementary rank polynomial equals (1+q+⋯+q⁵)H, multiplication by 1−q turns each run into its start monomial minus its exclusive-end monomial. The product also equals (1−q⁶)H. Comparing coefficients and summing in steps of six shows that the coefficient of q^t in H counts starts minus ends through rank t in the residue class of t. Above both the degree and all endpoints, the same formula gives equality of the endpoint totals in each residue.

**Definition 1.4 (Statistic on positive compositions).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient certificate requires an integral polynomial H with nonnegative coefficients for the Gaussian rank census after subtracting the divisor-three contribution. Prellberg's Theorem 2 in arXiv:2610.26878v1 supplies this positivity in the paper.

Match endpoints in each residue by rank and then by lexicographic label. At each rank, match the active source labels to the active matched labels in lexicographic order. The matched runs split into six-vertex packets. A correction vertex at offset j from anchor 3s has weight 3s+6j. A residual vertex at offset j in a packet based at rank b has weight b+(n+1)j. The transport uses the full sets of active labels at each rank, so consecutive packet ranks need not form cover steps in the cut lattice.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.quotient_coeff_eq_endpoint_prefix`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.residual_divisibility`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.statistic`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian](PrellbergFiveRowGaussian.md)
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection](PrellbergSixPartCorrection.md)
