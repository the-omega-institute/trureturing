# The minimum order for a subcubic complement

## Abstract

Thirty-five is the least order of an ordinary zero-forcing log-concavity failure when the complement has maximum degree at most three.

**Theorem 1.1 (The least order is thirty-five).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Below order 35, any violation occurs at white rank three and requires a complement component of order at most ten. For a representative of order m, the finite check counts the successful internal triples and quadruples and the successful pairs and triples having a common complement neighbor. At ambient order n, each such residue contributes n−m outside extensions. The checker verifies the rank-three inequality at every ambient order from max(5,m) through 34. The transport theorem applies these inequalities to all components, and the explicit order-35 witness attains the minimum.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog](SubcubicCatalog.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction](SubcubicSizeReduction.md)
