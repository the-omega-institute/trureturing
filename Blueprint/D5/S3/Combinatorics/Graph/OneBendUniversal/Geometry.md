# One-bend paths from separated marks

## Abstract

Assume x is injective and all vertex abscissae are negative. For each actual edge let a and b be the smaller and larger endpoint abscissae and d its mark. Require a at most 16d and d/2 less than b. Every vertex abscissa xk is less than d or greater than d/2. Distinct actual edges have distinct marks. If another edge with endpoint abscissae A and B in increasing order has mark w greater than d, require d/2 less than w, either A at most a or d/2 less than A, and either B at most b or b less than w. Place vertex i at (x_i, x_i squared). The bend has abscissa z = (ad + b squared + 4db)/(a + 5d) and ordinate (a+d)z-ad. These two affine edge traces yield the required one-bend drawing.

**Definition 1.1 (Universal point sets of matching order).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.UniversalStatement`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.UniversalStatement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

For every natural n there exists a finite set P of exactly n Euclidean plane points. Every simple graph on Fin n with an injective strict straight-line planar drawing has an injective vertex placement in P and a bend for each unordered pair. For each actual edge the two closed segments meet only at their bend, avoid all other vertices, and distinct edge paths meet only at images of common endpoints.

**Theorem 1.2 (One-bend paths from separated marks).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.graph_one_bend`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.graph_one_bend` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Assume x is injective and all vertex abscissae are negative. For each actual edge let a and b be the smaller and larger endpoint abscissae and d its mark. Require a at most 16d and d/2 less than b. Every vertex abscissa xk is less than d or greater than d/2. Distinct actual edges have distinct marks. If another edge with endpoint abscissae A and B in increasing order has mark w greater than d, require d/2 less than w, either A at most a or d/2 less than A, and either B at most b or b less than w. Place vertex i at (x_i, x_i squared). The bend has abscissa z = (ad + b squared + 4db)/(a + 5d) and ordinate (a+d)z-ad. These two affine edge traces yield the required one-bend drawing.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.UniversalStatement`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.graph_one_bend`
