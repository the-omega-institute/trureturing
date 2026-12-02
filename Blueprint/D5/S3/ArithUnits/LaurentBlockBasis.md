# An ordered basis of six-element Laurent blocks

## Abstract

An ordered Laurent basis propagates a triangular first block to all columns.

**Definition 1.1 (The six vectors of the first block).**

Lean statement: `D5/S3/ArithUnits/LaurentBlockBasis.blockVector`

*Formalization.* `D5/S3/ArithUnits/LaurentBlockBasis.blockVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pham The Nhan (2026). *Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions*. DOI: [10.48550/arxiv.2611.31887](https://doi.org/10.48550/arxiv.2611.31887). URL: <https://arxiv.org/abs/2611.31887v1>.

*Commentary.*

For a field F and d in F, write x = t², u = x + d, and f = ut + u − 1. In the two Laurent coordinates relative to (1,t), blockVector gives the ordered vectors (1,t,t²,f,tf,t²f). Its indices run from zero to five.

**Theorem 1.2 (From the first block to the whole matrix).**

Lean statement: `D5/S3/ArithUnits/LaurentBlockBasis.exists_ordered_basis`

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/LaurentBlockBasis.exists_ordered_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pham The Nhan (2026). *Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions*. DOI: [10.48550/arxiv.2611.31887](https://doi.org/10.48550/arxiv.2611.31887). URL: <https://arxiv.org/abs/2611.31887v1>.

*Commentary.*

Let w be a monic cubic over F with nonzero constant coefficient and put h = w(x)/x. For each d in F there is a basis B indexed by natural numbers whose vector at 6k + i is hᵏ times blockVector at i. The relation w(x) − hx = 0 presents the Laurent ring as a rank-three free module over F[h]. Two copies give rank six. A triangular basis change gives the ordered block vectors. For every Laurent-linear endomorphism M and every lower triangular six-by-six matrix c over F, assume that M applied to block vector j equals the combination with coefficients cᵢⱼ up to a vector divisible by w. Then the full matrix in B is lower triangular and has period six. At every diagonal position 6k + i its coefficient is cᵢᵢ.

## References

- Truth anchor: `D5/S3/ArithUnits/LaurentBlockBasis.blockVector`
- Truth anchor: `D5/S3/ArithUnits/LaurentBlockBasis.exists_ordered_basis`
