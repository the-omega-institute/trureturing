# Sparse split-prime valuation excess in A105751

## Abstract

Linear valuation excess occurs at a logarithmic-square number of indices.

**Theorem 1.1 (Cardinality of the exceptional set).**

$$\forall p \in \mathbb{N},\; \operatorname{Prime}(p) \Rightarrow \operatorname{mod}(p, 4) = 1 \Rightarrow \forall e \in \mathbb{R},\; 0 < e \Rightarrow \exists C \in \mathbb{R},\; 0 < C \land (\forall N \in \mathbb{N},\; 4 \le N \Rightarrow \left|\{n \mid 4 \le n \le N \land \frac{n}{p - 1} + e \cdot n \le \operatorname{padicValInt}(p, \operatorname{Im}(\operatorname{P}(0, n)))\}\right| \le C \cdot \operatorname{log}(N + 1)^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ShortIntervals/BalaA105751Sparsity.sparseExcess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the imaginary part of P(0,n) for the nth term. For an odd prime p, any pair of roots of k squared plus one modulo a positive power of p agree up to sign. Each residue class contributes at most the interval length divided by the modulus plus one. The square of the common content divides the product of the norms, so the content valuation is at most n divided by p − 1 plus the base-p logarithm of n squared plus one.

Let L be one plus the base-two logarithm of N + 1 and choose a positive integer K with epsilon times K at least four. Below KL there are fewer than KL indices. Above that threshold the common prime power bound separates two exceptions within a dyadic block by at least the block's lower endpoint divided by KL. Quotient bins then bound the count in each block, and summing across the blocks gives the square of the logarithm.

The valuation uses Mathlib's value at zero. The upper-tail bound is valid with that convention. Bala's pointwise split-prime asymptotic remains open.

## References

- Truth anchor: `D5/S3/Arith/ShortIntervals/BalaA105751Sparsity.sparseExcess`
- Dependency: [D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex](BalaA105751TwoIndex.md)
