# A binary counterexample to the GCD tensor determinant lower bound

## Abstract

The order-five binary GCD tensor on (5, 7) has resultant 91408 below the totient bound 331776.

Choudhury and Panigrahy's Conjecture 1 in arXiv:2506.24053v2 proposes a determinant lower bound for every order and dimension at least two and every ordered set of distinct positive integers. At order five and dimension two, the right side is the product of the fourth powers of the two ordinary Euler totients.

**Theorem 1.1 (The lower bound fails at order five and dimension two).**

Lean statement: `D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/choudhury-panigrahy-2026-gcd-tensor-lower-bound` (refuted) by `D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"choudhury-panigrahy-2026-gcd-tensor-lower-bound","declaration_gid":"D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Projesh Nath Choudhury, Krushnachandra Panigrahy (2026). *Positivity of GCD tensors and their determinants*. DOI: [10.1016/j.laa.2025.11.007](https://doi.org/10.1016/j.laa.2025.11.007). URL: <https://arxiv.org/abs/2506.24053v2>.

*Commentary.*

For an ordered input (s₁, s₂), each tensor entry is the gcd of the five indexed inputs. Definition 1.7 contracts over all four trailing indices independently, keeping their ordered multiplicities. At (5, 7) the two forms are (x+y)^4+4x^4 and (x+y)^4+6y^4. The coefficient lists in increasing powers of x are (1, 4, 6, 4, 5) and (7, 4, 6, 4, 1).

The formal determinant substitutes (X, 1) into the ordered contractions and uses the Sylvester determinant with degree parameters 4 and 4. A determinant-one block operation reduces the integer matrix to block upper triangular form with diagonal determinants 91408 and 1. Coefficient base change gives the same value over the reals. The ordinary totients are 4 and 6, giving 4^4 times 6^4 = 331776.

The source determinant is the normalized homogeneous resultant. For two quartics the fixed-degree determinant realizes this normalization. The complex projective common-root test includes (1, 0) when both leading affine coefficients vanish, and the determinant takes the value 1 on (x^4, y^4). The Problems dossier gives the comparison through the universal coefficient polynomials.

The theorem negates the lower bound in the binary order-five scope. This instance refutes the universal lower-bound clause and therefore Conjecture 1 as stated. The conjecture's equality characterization is a separate assertion.

## References

- Truth anchor: `D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result`
