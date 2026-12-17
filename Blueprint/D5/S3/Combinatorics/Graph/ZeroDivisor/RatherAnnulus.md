# Rather’s annular bound for zero-divisor graph roots

## Abstract

For primes p < q and h ≥ 3, let G be the graph of nonzero residues in ℤ/(pʰq) with a nonzero annihilator. Distinct vertices are adjacent exactly when their product is zero. If x ≠ −1 is a complex root of the independence polynomial on all vertices, then ½ < |1 + x| < 2.

**Theorem 1.1 (Rather’s annular bound for zero-divisor graph roots).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus` (`✓ std3`). ∎

*Resolves.* `Problems/rather-2026-remark-3-6-annular-root-bound` (proved) by `D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rather-2026-remark-3-6-annular-root-bound","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Bilal Ahmad Rather (2026). *Combinatorial and analytic aspects of independence polynomials of zero divisor graphs*. DOI: [10.48550/arXiv.2606.04789](https://doi.org/10.48550/arXiv.2606.04789). URL: <https://arxiv.org/abs/2606.04789v1>.

*Commentary.*

For primes p < q and h ≥ 3, let G be the graph of nonzero residues in ℤ/(pʰq) with a nonzero annihilator. Distinct vertices are adjacent exactly when their product is zero. If x ≠ −1 is a complex root of the independence polynomial on all vertices, then ½ < |1 + x| < 2.

The counting identity instantiates Theorem 3.4 of arXiv:2606.04789v2 on the native graph. At y = 1 + x the inner estimate factors the least power of y and the outer estimate divides by the greatest. The two exclusions include equality. This proves the annular clause of Remark 3.6.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterRadius](Rather/OuterRadius.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph](Rather/PrimePowerGraph.md)
