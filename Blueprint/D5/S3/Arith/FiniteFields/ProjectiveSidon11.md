# The projective 2-Sidon maximum over the field with eleven elements

## Abstract

The largest projective 2-Sidon sets over the field with eleven elements have size six.

**Definition 1.1 (Projective 2-Sidon sets).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon11.IsProjectiveTwoSidon`

*Formalization.* `D5/S3/Arith/FiniteFields/ProjectiveSidon11.IsProjectiveTwoSidon` (`✓ std3`).

*Citation.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

A subset A of the field 𝔽₁₁ is projective 2-Sidon if, for every triple (a,b,c) with b² − ac ≠ 0, at most two two-element subsets {u,v} of A satisfy auv + b(u+v) + c = 0. The equation is symmetric in u and v, and u ≠ v. Multiplication of the coefficients by a nonzero scalar multiplies the equation by that scalar and b² − ac by its square, so counting with triples is equivalent to counting with projective classes [a:b:c].

**Theorem 1.2 (The exact maximum is six).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon11.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/ProjectiveSidon11.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

The set {0,1,2,3,4,6} has six elements and is projective 2-Sidon over 𝔽₁₁. Every projective 2-Sidon subset of 𝔽₁₁ has at most six elements. This determines the case q = 11, h = 2 of Nagy and Weiner's Problem 6.4 in arXiv:2610.28541v1. The problem for arbitrary q and h remains open.

Each two-element subset has one representative with residues in increasing order. For the attaining set, test the eleven triples (0,1,c) and the 110 triples (1,b,c) with c ≠ b². Every admissible coefficient triple scales to one of these two charts.

For the upper bound, the reflection u ↦ −c − u gives the pairs on the chart (0,1,c). The check examines all 330 seven-element subsets. In each subset some reflection has at least three pairs of distinct elements. Any larger set contains a seven-element subset and inherits its three pairs.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon11.IsProjectiveTwoSidon`
- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon11.result`
