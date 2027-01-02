# Limit of finite label evaluations

## Abstract

Finite label averages converge pointwise to the uniform determinant average of equation (13).

**Theorem 1.1 (Pointwise convergence to the uniform labelling average).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.tendsto_paperMatrix_average`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.tendsto_paperMatrix_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct labels, replacing each label by its increasing rank preserves the matrix entries. Every bijective ranking has the same number of embeddings into the available labels. A union bound over unordered vertex pairs bounds the fraction of colliding maps by the number of pairs divided by the label count. A uniform determinant bound at each fixed complex point then gives evaluation convergence.

**Theorem 1.2 (The limit polynomial in label coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.eval_bijectiveLabelPolynomial_eq_paperAverage`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.eval_bijectiveLabelPolynomial_eq_paperAverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reindex the vertex-indexed matrix along the labelling equivalence in both rows and columns. This gives equation (13) at the complex evaluation point and with s equal to the imaginary unit. The determinant is invariant under this simultaneous reindexing. The normalization is the factorial of the vertex count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.eval_bijectiveLabelPolynomial_eq_paperAverage`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.tendsto_paperMatrix_average`
